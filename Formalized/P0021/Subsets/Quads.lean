module

public import Formalized.Common.Trichotomy.FrameSort
public import Formalized.P0021.Subsets.Differences
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# Pairs of points and their translations

We continue the study of the pairs `(a x, a (x + f))` that represent the points `x` of the open unit
ball of `K` in the strongly minimal structure `M`, and of the finite sets `diff` that represent the
differences of two points (`Formalized.P0021.Subsets.Differences`).

* `BallLabels.exists_isLocus_pair`: the curve of these pairs has a locus `X` in `M ^ 2`.
* `BallLabels.exists_isLocus_quad`: for every `t` in the ball, the curve of the quadruples that
  consist of the pairs of `x` and `x + t` has a locus in `M ^ 4`. It is the graph of the translation
  by `t`, up to finitely many possibilities.
* `BallLabels.eventually_quad_mem_same`: if the same element `t` is added to two points, then the
  set `diff` does not change, for almost all points `y` and almost all points `x`.
* `BallLabels.exists_differenceSet`: the locus `X` and the sets `diff` satisfy the conditions of
  `Trichotomy.DifferenceSet`. So they define a strongly minimal sort of `M`.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

namespace BallLabels

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace valLang K M] (G : BallLabels K L' M) {f t : K}

/-- The quadruple that consists of the pairs of `x` and `x + t`. -/
def quad (f t x : K) : Fin 4 → M := ![G.a x, G.a (x + f), G.a (x + t), G.a (x + t + f)]

/-- The first pair of a quadruple. -/
def _root_.P0021.fstPair (u : Fin 4 → M) : Fin 2 → M := ![u 0, u 1]

/-- The second pair of a quadruple. -/
def _root_.P0021.sndPair (u : Fin 4 → M) : Fin 2 → M := ![u 2, u 3]

@[simp] theorem fstPair_quad (f t x : K) : fstPair (G.quad f t x) = G.pair f x := rfl

@[simp] theorem sndPair_quad (f t x : K) : sndPair (G.quad f t x) = G.pair f (x + t) := rfl

/-- The relation between two quadruples that the first pairs and the second pairs have the same
difference. -/
def same : Set ((Fin 4 → M) × (Fin 4 → M)) :=
  {q | G.diff (sndPair q.1) (sndPair q.2) = G.diff (fstPair q.1) (fstPair q.2) ∧
    G.diff (sndPair q.2) (sndPair q.1) = G.diff (fstPair q.2) (fstPair q.1)}

variable {G} in
/-- The set `diff` is a definable function of two pairs. -/
theorem definable_diff {X : Type*} [PlotSpace L' M X] {g h : X → Fin 2 → M}
    (hg : L'.DefinableOver (univ : Set M) g) (hh : L'.DefinableOver (univ : Set M) h) :
    L'.DefinableOver (univ : Set M) fun x => G.diff (g x) (h x) :=
  .ofPred ((G.definableOver_diff G.definable_R).comp (.prodMk (.prodMk (hg.comp .fst)
    (hh.comp .fst)) .snd))

/-- The relation `same` is definable in `M`. -/
theorem definable_same : L'.IsDefinableSetOver (univ : Set M) G.same := by
  have h₁ : L'.DefinableOver (univ : Set M) fun u : Fin 4 → M => fstPair u := by
    unfold fstPair; fun_prop
  have h₂ : L'.DefinableOver (univ : Set M) fun u : Fin 4 → M => sndPair u := by
    unfold sndPair; fun_prop
  exact .and (Trichotomy.DifferenceSet.definableOver_setEq
      (definable_diff (h₂.comp .fst) (h₂.comp .snd)) (definable_diff (h₁.comp .fst) (h₁.comp .snd)))
    (Trichotomy.DifferenceSet.definableOver_setEq (definable_diff (h₂.comp .snd) (h₂.comp .fst))
      (definable_diff (h₁.comp .snd) (h₁.comp .fst)))

/-- The quadruple is a definable function of the point. -/
theorem def_quad (f t : K) : Def[K] (G.quad f t) := by
  have h := G.definable_a
  have hu (x : K) : x ∈ valLang.dcl K (univ : Set K) := (valLang.dcl K).le_closure _ (mem_univ x)
  exact .vecCons h (.vecCons (h.comp (by fun_prop (disch := apply hu))) (.vecCons
    (h.comp (by fun_prop (disch := apply hu))) (.vecCons (h.comp (by fun_prop (disch := apply hu)))
      .vecEmpty)))

/-- The curve of the quadruples is injective on the ball. -/
theorem injOn_quad (f t : K) : InjOn (G.quad f t) {x | v x < 1} := fun _ hx _ hy h =>
  G.injOn_a hx hy (congrFun h 0)

variable [IsAlgClosed K] [IsInduced K L' M] [IsSort valLang K M]

/-- The curve of the pairs that represent the points has a locus. -/
theorem exists_isLocus_pair (hM : L'.IsStronglyMinimal M) (hf : v f < 1) :
    ∃ X, IsLocus L' (G.pair f) X ∧ (∀ y, {u ∈ X | u 0 = y}.encard ≤ G.N) := by
  have hR := G.definable_R
  have hu (x : M) : x ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ x)
  let E : Set (Fin 2 → M) := {u | ((G.b f, u 0), u 1) ∈ G.R}
  have hE (y : M) : {u ∈ E | u 0 = y}.encard ≤ G.N := by
    refine (encard_le_encard_of_injOn (f := fun u : Fin 2 → M => u 1)
      (t := {s | ((G.b f, y), s) ∈ G.R}) ?_ ?_).trans (G.encard_add_le (G.b f) y)
    · rintro u ⟨hu, rfl⟩
      exact hu
    · rintro u ⟨-, hu⟩ u' ⟨-, hu'⟩ h
      ext i
      fin_cases i
      exacts [hu.trans hu'.symm, h]
  obtain ⟨X, hXE, hX⟩ := exists_isLocus hM (G.def_pair f) (G.injOn_pair f) (E := E)
    (DefinableOver.comp hR (g := fun u : Fin 2 → M => ((G.b f, u 0), u 1))
      (by fun_prop (disch := apply hu))) hE
    (eventually_ball.mono fun x hx => G.add_mem f x hf hx)
  refine ⟨X, hX, fun y => (encard_le_encard ?_).trans (hE y)⟩
  exact fun u hu => ⟨hXE hu.1, hu.2⟩

/-- For every `t` in the ball the curve of the quadruples has a locus. -/
theorem exists_isLocus_quad (hM : L'.IsStronglyMinimal M) (hf : v f < 1) (ht : v t < 1) :
    ∃ X, IsLocus L' (G.quad f t) X := by
  have hR := G.definable_R
  have hu (x : M) : x ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ x)
  let E : Set (Fin 4 → M) := {u | ((G.b f, u 0), u 1) ∈ G.R ∧ ((G.b t, u 0), u 2) ∈ G.R ∧
    ((G.b f, u 2), u 3) ∈ G.R}
  have hE (y : M) : {u ∈ E | u 0 = y}.encard ≤ (G.N * (G.N * G.N) : ℕ) := by
    refine (encard_le_encard ?_).trans (encard_exists_le (G.encard_add_le (G.b f) y)
      (Q := fun s₁ (u : Fin 4 → M) => ∃ s₂, ((G.b t, y), s₂) ∈ G.R ∧
        ((u 0 = y ∧ u 1 = s₁ ∧ u 2 = s₂) ∧ ((G.b f, s₂), u 3) ∈ G.R)) fun s₁ =>
        encard_exists_le (G.encard_add_le (G.b t) y) fun s₂ => ?_)
    · rintro u ⟨⟨h₁, h₂, h₃⟩, rfl⟩
      exact ⟨u 1, h₁, u 2, h₂, ⟨rfl, rfl, rfl⟩, h₃⟩
    · refine (encard_le_encard_of_injOn (f := fun u : Fin 4 → M => u 3)
        (t := {s | ((G.b f, s₂), s) ∈ G.R}) ?_ ?_).trans (G.encard_add_le (G.b f) s₂)
      · rintro u ⟨-, hu⟩
        exact hu
      rintro u ⟨⟨h₀, h₁, h₂⟩, -⟩ u' ⟨⟨h₀', h₁', h₂'⟩, -⟩ h
      ext i
      fin_cases i
      exacts [h₀.trans h₀'.symm, h₁.trans h₁'.symm, h₂.trans h₂'.symm, h]
  obtain ⟨X, -, hX⟩ := exists_isLocus hM (G.def_quad f t) (G.injOn_quad f t) (E := E)
    (.and (DefinableOver.comp hR (g := fun u : Fin 4 → M => ((G.b f, u 0), u 1))
        (by fun_prop (disch := apply hu)))
      (.and (DefinableOver.comp hR (g := fun u : Fin 4 → M => ((G.b t, u 0), u 2))
          (by fun_prop (disch := apply hu)))
        (DefinableOver.comp hR (g := fun u : Fin 4 → M => ((G.b f, u 2), u 3))
          (by fun_prop (disch := apply hu))))) hE
    (eventually_ball.mono fun x hx => ⟨G.add_mem f x hf hx, G.add_mem t x ht hx,
      G.add_mem f (x + t) hf (v.map_add_lt hx ht)⟩)
  exact ⟨X, hX⟩

/-- **The difference does not change if `t` is added to both points**, for almost all `y` and almost
all `x`. -/
theorem eventually_quad_mem_same (hM : L'.IsStronglyMinimal M) (hf : v f < 1) (ht : v t < 1)
    {D : K → Set M} (hD : ∀ᶠ w in ballFilter K, ∀ᶠ y in ballFilter K,
      G.diff (G.pair f (y + w)) (G.pair f y) = D w) :
    ∀ᶠ y in ballFilter K, ∀ᶠ x in ballFilter K, (G.quad f t x, G.quad f t y) ∈ G.same := by
  obtain ⟨X, hX⟩ := G.exists_isLocus_quad hM hf ht
  -- the elements `w` such that `w` and `-w` have the property in the hypothesis
  let W : Set K := {w | v w < 1 ∧
    (∀ᶠ y in ballFilter K, G.diff (G.pair f (y + w)) (G.pair f y) = D w) ∧
    ∀ᶠ y in ballFilter K, G.diff (G.pair f (y + -w)) (G.pair f y) = D (-w)}
  have hW : W.Infinite := infinite_of_eventually_ball
    (eventually_ball.and (hD.and (eventually_ball_neg_iff.2 hD)))
  have _ : Infinite W := hW.to_subtype
  refine hX.eventually_eventually hM G.definable_same (ι := W)
    (u := fun w y => G.quad f t (y + w)) (fun w w' hww' => ?_) (fun w => ?_) fun w => ?_
  · refine eventually_ball.mono fun y hy h => hww' (Subtype.ext ?_)
    exact add_left_cancel (G.injOn_quad f t (v.map_add_lt hy w.2.1) (v.map_add_lt hy w'.2.1) h)
  · exact (eventually_ball_add_iff w.2.1).2 hX.eventually_mem
  · obtain ⟨w, hw, h₁, h₂⟩ := w
    have h₃ := (eventually_ball_add_iff (v.map_add_lt hw ht)).2 h₂
    filter_upwards [h₁, (eventually_ball_add_iff ht).2 h₁, (eventually_ball_add_iff hw).2 h₂, h₃]
      with y h₁ h₂ h₃ h₄
    rw [add_neg_cancel_right] at h₃
    rw [show y + (w + t) + -w = y + t by ring, ← add_assoc] at h₄
    rw [add_right_comm] at h₂
    exact ⟨h₂.trans h₁.symm, h₄.trans h₃.symm⟩

/-- The locus of the pairs and the sets that represent differences satisfy the conditions of
`Trichotomy.DifferenceSet`. -/
theorem exists_differenceSet (hM : L'.IsStronglyMinimal M)
    (hacl : ∀ A : Set M, A.Finite → L'.acl M A ≠ Set.univ) (hf : v f < 1) :
    ∃ (A : Set M) (Q : Trichotomy.DifferenceSet L' A 2), Q.δ = G.diff ∧ IsLocus L' (G.pair f) Q.X ∧
      ∀ y, {u ∈ Q.X | u 0 = y}.encard ≤ G.N := by
  obtain ⟨X, hX, hXN⟩ := G.exists_isLocus_pair hM hf
  -- a finite set of parameters
  obtain ⟨s₁, c₁, F₁, -, hF₁, hc₁⟩ := hX.definable.exists_family
  obtain ⟨A, hA, hXA, hRA⟩ : ∃ A : Set M, A.Finite ∧ L'.IsDefinableSetOver A X ∧
      L'.IsDefinableSetOver A G.R := by
    have h : L'.IsDefinableSetOver (univ : Set M) {u : Fin 3 → M | ((u 0, u 1), u 2) ∈ G.R} :=
      DefinableOver.comp G.definable_R (g := fun u : Fin 3 → M => ((u 0, u 1), u 2)) (by fun_prop)
    obtain ⟨s₂, c₂, F₂, -, hF₂, hc₂⟩ := h.exists_family
    refine ⟨range c₁ ∪ range c₂, (finite_range _).union (finite_range _), ?_, ?_⟩
    · rw [← hc₁]
      exact (hF₁.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i =>
        (L'.dcl M).le_closure _ (.inl (mem_range_self i)))
    · have h₁ : L'.IsDefinableSetOver (range c₁ ∪ range c₂) (F₂ c₂) :=
        (hF₂.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i =>
          (L'.dcl M).le_closure _ (.inr (mem_range_self i)))
      rw [hc₂] at h₁
      exact DefinableOver.comp h₁ (g := fun q : (M × M) × M => ![q.1.1, q.1.2, q.2]) (by fun_prop)
  have hacl' (B : Set M) (hB : B.Finite) (F : Set M) (hF : F.Finite) :
      L'.acl M (A ∪ B ∪ F) ≠ Set.univ := hacl _ ((hA.union hB).union hF)
  have hu (x : M) : x ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ x)
  -- the sets for almost all pairs of points are not empty
  let S : Set ((Fin 2 → M) × (Fin 2 → M)) :=
    {q | (G.diff q.1 q.2).Nonempty ∧ (G.diff q.2 q.1).Nonempty}
  have hS : L'.IsDefinableSetOver (univ : Set M) S := by
    refine .and ?_ ?_
    · exact .exists_elem (.mem (definable_diff (by fun_prop) (by fun_prop)) (by fun_prop))
    · exact .exists_elem (.mem (definable_diff (by fun_prop) (by fun_prop)) (by fun_prop))
  have h₁ : ∀ᶠ y in ballFilter K, ∀ᶠ x in ballFilter K, (G.pair f x, G.pair f y) ∈ S := by
    have _ : Infinite {w : K | v w < 1} := (infinite_of_eventually_ball eventually_ball).to_subtype
    refine hX.eventually_eventually hM hS (ι := {w : K | v w < 1})
      (u := fun w y => G.pair f (y + w)) (fun w w' hww' => ?_) (fun w => ?_) fun w => ?_
    · refine eventually_ball.mono fun y hy h => hww' (Subtype.ext ?_)
      exact add_left_cancel (G.injOn_pair f (v.map_add_lt hy w.2) (v.map_add_lt hy w'.2) h)
    · exact (eventually_ball_add_iff w.2).2 hX.eventually_mem
    · refine eventually_ball.mono fun y hy => ⟨⟨_, b_mem_diff hf w.2 hy⟩, G.b (-w), ?_⟩
      have h := b_mem_diff (G := G) hf (w := -w) (by rw [Valuation.map_neg]; exact w.2)
        (v.map_add_lt hy w.2)
      rwa [add_neg_cancel_right] at h
  -- so there are two independent elements of `X` with this property
  let P : Set (Fin 2 → M) := {q | (X \ {u | (u, q) ∈ S}).Finite}
  have hP : L'.IsDefinableSetOver (univ : Set M) P := by
    have hXd := hX.definable
    refine (congrArg (L'.DefinableOver _) (funext fun q => propext not_infinite)).mp
      (.not (hM.definableOver_infinite (S := fun q => X \ {u | (u, q) ∈ S}) (.ofPred (.and ?_
        (.not ?_)))))
    · exact DefinableOver.comp hXd .snd
    · exact DefinableOver.comp hS (.prodMk .snd .fst)
  have h₂ : ∀ᶠ y in ballFilter K, G.pair f y ∈ P := h₁.mono fun y hy =>
    (hX.eventually_iff (S := {u | (u, G.pair f y) ∈ S}) (DefinableOver.comp hS
      (g := fun u : Fin 2 → M => (u, G.pair f y)) (.prodMk .id (.const_tuple fun i => hu _)))).1 hy
  have h₃ : (X ∩ P).Infinite := by
    intro hfin
    obtain ⟨x, hx, hx'⟩ := ((hX.eventually_mem.and h₂).and
      (eventually_notMem_of_finite (G.injOn_pair f) hfin)).exists
    exact hx' hx
  obtain ⟨w, ⟨hwX, hwP⟩, hwA⟩ := hM.exists_not_subset_acl (A := A)
    (fun F hF => by simpa using hacl' ∅ finite_empty F hF) (S := X ∩ P) (.and hX.definable hP) h₃
  obtain ⟨u, ⟨huX, huS⟩, huA⟩ := hM.exists_not_subset_acl (A := A ∪ range w)
    (fun F hF => hacl' _ (finite_range w) F hF) (S := X ∩ {u | (u, w) ∈ S})
    (.and hX.definable (DefinableOver.comp hS (g := fun u : Fin 2 → M => (u, w))
      (.prodMk .id (.const_tuple fun i => hu _)))) (by
      have h := hX.infinite.sdiff hwP
      rwa [Set.sdiff_sdiff_right_self] at h)
  -- the second component is algebraic over the first one
  have hfst {u : Fin 2 → M} (hu : u ∈ X) : range u ⊆ L'.acl M (A ∪ {u 0}) := by
    have h₀ : u 0 ∈ L'.dcl M (A ∪ {u 0}) := (L'.dcl M).le_closure _ (.inr rfl)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (L'.acl M).le_closure _ (.inr rfl)
    · refine Trichotomy.mem_acl_of_finite (S := {m | (![u 0, m] : Fin 2 → M) ∈ X}) ?_ ?_ ?_
      · exact DefinableOver.comp (hXA.mono subset_union_left) (g := fun m : M => ![u 0, m])
          (by fun_prop (disch := assumption))
      · refine Set.Finite.of_finite_image (f := fun m : M => (![u 0, m] : Fin 2 → M))
          ((finite_of_encard_le_coe (hXN (u 0))).subset ?_) fun m _ m' _ h => congrFun h 1
        rintro _ ⟨m, hm, rfl⟩
        exact ⟨hm, rfl⟩
      · have h : (![u 0, u 1] : Fin 2 → M) = u := by ext i; fin_cases i <;> rfl
        exact h.symm ▸ hu
  have hsub {B C : Set M} (h : C ⊆ L'.acl M B) : L'.acl M C ⊆ L'.acl M B := fun x hx =>
    ClosureOperator.mem_closure_trans h hx
  have hle (B : Set M) : B ⊆ L'.acl M B := (L'.acl M).le_closure B
  refine ⟨A, {
    X := X
    definable_X := hXA
    infinite_X := hX.infinite
    minimal := hX.minimal
    δ := G.diff
    definable_δ := G.definableOver_diff hRA
    finite_δ := fun u w => finite_of_encard_le_coe (G.encard_diff_le u w)
    N := G.N * G.N
    fibre := fun z u => by
      refine (encard_le_encard ?_).trans (G.encard_diff_fibre_le z u)
      exact fun w hw => hw.2
    exists_pair := ⟨u, huX, w, hwX, huA, fun h => ?_, huS⟩ }, rfl, hX, hXN⟩
  -- the exchange property
  have h₄ : w 0 ∉ L'.acl M A := fun h => hwA ((hfst hwX).trans (hsub (union_subset (hle A)
    (singleton_subset_iff.2 h))))
  have h₅ : w 0 ∈ L'.acl M (A ∪ {u 0}) := hsub (union_subset (subset_union_left.trans (hle _))
    (hfst huX)) (h (mem_range_self 0))
  have h₆ : u 0 ∈ L'.acl M (A ∪ {w 0}) := hM.isPregeometry_acl.hasSteinitzExchange _ ⟨h₅, h₄⟩
  refine huA ((hfst huX).trans (hsub (union_subset (subset_union_left.trans (hle _))
    (singleton_subset_iff.2 ((L'.acl M).monotone (union_subset_union_right A ?_) h₆)))))
  exact singleton_subset_iff.2 (mem_range_self 0)

end BallLabels

end P0021
