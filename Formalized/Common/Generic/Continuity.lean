module

public import Formalized.Common.Generic.Points
import Formalized.Common.Generic.Nhds
import Formalized.Common.Generic.OneVariable
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Group

/-!
# Definable functions are continuous at generic points

Let `K` be a saturated o-minimal expansion of an ordered field, and let `f : X → Y` be a map between
spaces with coordinates that is definable over a small set `D`. Then `f` is continuous near every
point `a` that is generic over `D` (`IsGen.eventually_continuousAt`).

The proof is an induction on the number of coordinates of `a = (a', t)`. The function `f (a', ·)` of
one variable is monotone near `t`. The same is true for `f (x, ·)` for all `x` near `a'`, because
`a'` is generic. So near `(a', t)` the function `f` is enclosed between two functions `f (·, y₁)`
and `f (·, y₂)` with `y₁ < t < y₂`, and these are continuous at `a'` by the induction hypothesis.
-/

@[expose] public section

open Set Filter Topology Cardinal CoordSpace

universe u v w

/-- A map to a space with coordinates is continuous at a point if all coordinates of its values
are. -/
theorem CoordSpace.continuousAt_of_coord {K : Type w} [Field K] [TopologicalSpace K] {X Y : Type w}
    [TopologicalSpace X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
    {f : X → Y} {a : X} (h : ∀ j, ContinuousAt (fun x => coord K (f x) j) a) :
    ContinuousAt f a := by
  have h₁ : ContinuousAt (fun x => coord K (f x)) a := continuousAt_pi.2 h
  simpa [Function.comp_def] using
    (continuous_coordEquiv_symm (K := K) (X := Y)).continuousAt.comp h₁

namespace FirstOrder.Language

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D : Set K} {a : X}

/-- The induction step of the theorem on continuity at generic points: if all definable functions
are continuous at `a`, whenever `a` is generic over their parameters, then the same holds for
functions at the pair `(a, t)`. -/
private theorem continuousAt_prod (hK : IsBig L K κ)
    (ih : ∀ {D : Set K}, #D < κ → IsGen L D a → ∀ {f : X → K}, L.DefinableOver D f →
      ContinuousAt f a) (hD : #D < κ) {t : K} (ha : IsGen L D (a, t)) {f : X → K → K}
    (hf : L.DefinableOver D fun p : X × K => f p.1 p.2) :
    ContinuousAt (fun p : X × K => f p.1 p.2) (a, t) := by
  have ht : t ∉ L.dcl K (D ∪ crd a) := isGen_self_iff.1 (isGen_prod_iff.1 ha).2
  have hfa : L.DefinableOver (D ∪ crd a) (f a) :=
    (hf.mono subset_union_left).comp ((DefinableOver.const_point (K := K) (x := a)
      (subset_union_right.trans ((L.dcl K).le_closure _))).prodMk .id)
  -- `f a` is monotone or antitone on an interval `(c, e)` around `t` such that `a` is generic over
  -- `D` and `c`, `e`
  obtain ⟨c₀, hc₀, e₀, he₀, hmono⟩ := exists_monotoneOn_or_antitoneOn hfa ht
  obtain ⟨c, e, ⟨hc₁, hc₂, he₁, he₂⟩, hgen⟩ := ha.exists_Ioo hK hD hc₀ he₀
  have hfin : ∀ c e : K, #(D ∪ {c, e} : Set K) < κ := fun c e =>
    hK.mk_union_lt hD (hK.mk_lt_of_finite (toFinite _))
  -- for all `x` near `a`, the value `f x s` lies between `f x y₁` and `f x y₂` if
  -- `c < y₁ ≤ s ≤ y₂ < e`
  have h₁ : ∀ᶠ x in 𝓝 a, ∀ y₁ s y₂ : K, c < y₁ → y₁ ≤ s → s ≤ y₂ → y₂ < e →
      (f x y₁ ≤ f x s ∧ f x s ≤ f x y₂) ∨ (f x y₂ ≤ f x s ∧ f x s ≤ f x y₁) := by
    refine (isGen_prod_iff.1 hgen).1.eventually hK (hfin c e) ?_ fun y₁ s y₂ h₁ h₂ h₃ h₄ => ?_
    · have hc : c ∈ L.dcl K (D ∪ {c, e}) := (L.dcl K).le_closure _ (by simp)
      have he : e ∈ L.dcl K (D ∪ {c, e}) := (L.dcl K).le_closure _ (by simp)
      have hf' := hf.mono (subset_union_left (t := {c, e}))
      fun_prop (disch := assumption)
    · have hy₁ : y₁ ∈ Ioo c₀ e₀ := ⟨hc₁.trans h₁, (h₂.trans h₃).trans_lt (h₄.trans he₂)⟩
      have hs : s ∈ Ioo c₀ e₀ := ⟨hy₁.1.trans_le h₂, h₃.trans_lt (h₄.trans he₂)⟩
      have hy₂ : y₂ ∈ Ioo c₀ e₀ := ⟨hs.1.trans_le h₃, h₄.trans he₂⟩
      rcases hmono with h | h
      · exact .inl ⟨h hy₁ hs h₂, h hs hy₂ h₃⟩
      · exact .inr ⟨h hs hy₂ h₃, h hy₁ hs h₂⟩
  -- let `ε > 0`; there is an interval around `t` on which `f a` differs from `f a t` by less
  -- than `ε`, and we can choose `y₁ < t < y₂` in it such that `a` is generic over `y₁`, `y₂`
  refine (nhds_basis_abs_sub_lt (f a t)).tendsto_right_iff.2 fun ε hε => ?_
  have h₂ : ∀ᶠ s in 𝓝 t, |f a s - f a t| < ε :=
    (eventually_continuousAt_of_notMem_dcl hfa ht).self_of_nhds.eventually
      ((nhds_basis_abs_sub_lt _).mem_of_mem hε)
  obtain ⟨c', e', ⟨hc', he'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (h₂.and (Ioo_mem_nhds hc₂ he₁))
  obtain ⟨y₁, y₂, ⟨hy₁, hy₁', hy₂', hy₂⟩, hgen'⟩ := ha.exists_Ioo hK hD hc' he'
  -- by the induction hypothesis the functions `f · y₁` and `f · y₂` are continuous at `a`
  have h₃ : ∀ y ∈ ({y₁, y₂} : Set K), |f a y - f a t| < ε → ∀ᶠ x in 𝓝 a, |f x y - f a t| < ε :=
    fun y hy hlt => by
      have hyD : y ∈ L.dcl K (D ∪ {y₁, y₂}) := (L.dcl K).le_closure _ (.inr hy)
      have hf' := hf.mono (subset_union_left (t := {y₁, y₂}))
      have h₄ : ContinuousAt (fun x => f x y) a := ih (hfin y₁ y₂) (isGen_prod_iff.1 hgen').1
        (by fun_prop (disch := assumption))
      exact (h₄.sub continuousAt_const).abs.eventually_lt continuousAt_const hlt
  have hy₁mem := hsub ⟨hy₁, hy₁'.trans he'⟩
  have hy₂mem := hsub ⟨hc'.trans hy₂', hy₂⟩
  have h₄ := (h₁.and ((h₃ y₁ (by simp) hy₁mem.1).and (h₃ y₂ (by simp) hy₂mem.1))).prod_mk
    (Ioo_mem_nhds hy₁' hy₂')
  rw [← nhds_prod_eq] at h₄
  filter_upwards [h₄] with p ⟨⟨h₅, h₆, h₇⟩, hp⟩
  rw [abs_lt] at h₆ h₇
  change |f p.1 p.2 - f a t| < ε
  rw [abs_lt]
  rcases h₅ y₁ p.2 y₂ hy₁mem.2.1 hp.1.le hp.2.le hy₂mem.2.2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    constructor <;> linarith

/-- A map that is definable over `D` is continuous near every point that is generic over `D`. -/
theorem IsGen.eventually_continuousAt (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a)
    {f : X → Y} (hf : L.DefinableOver D f) : ∀ᶠ x in 𝓝 a, ContinuousAt f x := by
  -- the set of the points of continuity is definable, so it is enough to look at the point `a`
  refine ha.eventually hK hD (.continuousAt (F := fun _ => f) (by fun_prop) .id) ?_
  -- induction on the number of the coordinates
  have h₁ : ∀ (n : ℕ) {D : Set K}, #D < κ → ∀ {a : Fin n → K}, IsGen L D a →
      ∀ {f : (Fin n → K) → K}, L.DefinableOver D f → ContinuousAt f a := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ => continuous_of_discreteTopology.continuousAt
    | succ n ih =>
      intro D hD a ha f hf
      have hcons : (Fin.cons (a 0) (Fin.tail a) : Fin (n + 1) → K) = a := Fin.cons_self_tail a
      have hgen : IsGen L D (Fin.tail a, a 0) := isGen_cons_iff.1 (hcons.symm ▸ ha)
      have h₂ := continuousAt_prod hK (fun hD ha _ hf => ih hD ha hf) hD hgen
        (f := fun x s => f (Matrix.vecCons s x)) (by fun_prop)
      have h₃ : Continuous fun x : Fin (n + 1) → K => (Fin.tail x, x 0) :=
        (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)
      have h₄ := ContinuousAt.comp (f := fun x : Fin (n + 1) → K => (Fin.tail x, x 0)) h₂
        h₃.continuousAt
      refine h₄.congr (.of_forall fun x => ?_)
      exact congrArg f (Fin.cons_self_tail x)
  refine continuousAt_of_coord (K := K) fun j => ?_
  let e := Fintype.equivFin (Idx K X)
  have h₂ : IsGen L D (coord K a ∘ e.symm) :=
    IsGen.comp_injective (v := coord K a) ha e.symm.injective
  have h₃ := h₁ _ hD h₂ (f := fun v => coord K (f ((coordEquiv K X).symm fun i => v (e i))) j)
    ((DefinableOver.apply j).comp (hf.comp ((DefinableCoord.symm.mono (empty_subset D)).comp
      (.pi fun i => DefinableOver.apply (e i)))).coord)
  have h₄ : Continuous fun x : X => coord K x ∘ e.symm :=
    continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_coord
  have h₅ := ContinuousAt.comp (f := fun x : X => coord K x ∘ e.symm) (x := a) h₃ h₄.continuousAt
  simpa [Function.comp_def] using h₅

end FirstOrder.Language
