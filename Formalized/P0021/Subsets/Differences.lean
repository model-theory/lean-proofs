module

public import Formalized.P0021.Subsets.Locus
public import Formalized.P0021.Subsets.Normal
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# Finite sets that represent differences

Let `M` be a strongly minimal structure with labels `a x` for the points and `b t` for the
translations of the open unit ball of `K` (`P0021.BallLabels`). We represent a point `x` by the pair
`(a x, a (x + f))` (`BallLabels.pair`), where `f` is a suitable element of the ball, and the
difference of two points `x` and `y` by the set `BallLabels.diff` of all `z` that satisfy the
relation of the translations for both components of the pairs. This set has a bounded number of
elements, it contains `b (x - y)`, and it is definable in `M` in terms of the two pairs.

The set `diff` depends only on the difference of the two points
(`BallLabels.exists_difference`): for a suitable `f` and almost all `w`, the set that belongs to the
points `y + w` and `y` is the same for almost all `y`. In particular it does not change if the same
element of the ball is added to both points, because the filter of the ball is invariant under
translations.

For the choice of `f` let `E ω π` be the set of all `z` such that `z` and `ω` translate `π` to the
same element, up to finitely many possibilities. For given `ω` only finitely many `z` belong to
`E ω π` for infinitely many `π`. For the other `z` there are only finitely many `π`. So for given
`w` and `y` there is only a bounded number of `f` such that an element `z` of this second kind
belongs to `E (b w) (a y)` and to `E (b w) (a (y + f))`. If we take more elements `f` than this
number, then one of them has the required property.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

namespace BallLabels

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace valLang K M] (G : BallLabels K L' M)

/-- The pair of labels that represents the point `x`. -/
def pair (f x : K) : Fin 2 → M := ![G.a x, G.a (x + f)]

/-- The set that represents the difference of the points that belong to the pairs `u` and `w`. -/
def diff (u w : Fin 2 → M) : Set M := {z | ((z, w 0), u 0) ∈ G.R ∧ ((z, w 1), u 1) ∈ G.R}

variable {G} {f x y t w : K}

/-- The label of the translation by `w` belongs to the set that represents the difference of `y + w`
and `y`. -/
theorem b_mem_diff (hf : v f < 1) (hw : v w < 1) (hy : v y < 1) :
    G.b w ∈ G.diff (G.pair f (y + w)) (G.pair f y) := by
  refine ⟨G.add_mem w y hw hy, ?_⟩
  have h := G.add_mem w (y + f) hw (v.map_add_lt hy hf)
  rwa [show y + f + w = y + w + f by ring] at h

variable (G)

/-- The set `diff u w` has at most `N` elements. -/
theorem encard_diff_le (u w : Fin 2 → M) : (G.diff u w).encard ≤ G.N := by
  have h : G.diff u w ⊆ {z | ((z, w 0), u 0) ∈ G.R} := fun z hz => hz.1
  exact (encard_le_encard h).trans (G.encard_fst_le (w 0) (u 0))

/-- Given `z` and `u`, there are at most `N * N` pairs `w` such that `z` belongs to `diff u w`. -/
theorem encard_diff_fibre_le (z : M) (u : Fin 2 → M) :
    {w | z ∈ G.diff u w}.encard ≤ (G.N * G.N : ℕ) := by
  refine (encard_le_encard_of_injOn (f := fun w : Fin 2 → M => (w 0, w 1))
    (t := {s | ((z, s), u 0) ∈ G.R} ×ˢ {s | ((z, s), u 1) ∈ G.R}) (fun w hw => hw) ?_).trans ?_
  · intro w _ w' _ h
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  · rw [encard_prod, Nat.cast_mul]
    exact mul_le_mul' (G.encard_snd_le z (u 0)) (G.encard_snd_le z (u 1))

/-- The set `diff` is definable in `M`, over all parameters over which `R` is definable. -/
theorem definableOver_diff {A : Set M} (hR : L'.IsDefinableSetOver A G.R) :
    L'.DefinableOver A fun q : ((Fin 2 → M) × (Fin 2 → M)) × M => q.2 ∈ G.diff q.1.1 q.1.2 := by
  refine .and ?_ ?_
  · exact DefinableOver.comp hR (g := fun q : ((Fin 2 → M) × (Fin 2 → M)) × M =>
      ((q.2, q.1.2 0), q.1.1 0)) (by fun_prop)
  · exact DefinableOver.comp hR (g := fun q : ((Fin 2 → M) × (Fin 2 → M)) × M =>
      ((q.2, q.1.2 1), q.1.1 1)) (by fun_prop)

/-- The pair that represents a point is a definable function of the point. -/
theorem def_pair (f : K) : Def[K] (G.pair f) := by
  have h := G.definable_a
  have hf : f ∈ valLang.dcl K (univ : Set K) := (valLang.dcl K).le_closure _ (mem_univ f)
  exact .vecCons h (.vecCons (h.comp (by fun_prop (disch := assumption))) .vecEmpty)

/-- Different points are represented by different pairs. -/
theorem injOn_pair (f : K) : InjOn (G.pair f) {x | v x < 1} := fun _ hx _ hy h =>
  G.injOn_a hx hy (congrFun h 0)

variable [IsAlgClosed K]

/-- The choice of the element `f`: for almost all `w` the sets `diff` that belong to `y + w` and `y`
are contained in the same finite set, for almost all `y`. -/
theorem exists_diff_subset [IsInduced K L' M] [IsSort valLang K M] (hM : L'.IsStronglyMinimal M) :
    ∃ f : K, v f < 1 ∧ ∃ Z : M → Set M, (∀ ω, (Z ω).Finite) ∧ ∀ᶠ w in ballFilter K,
      ∀ᶠ y in ballFilter K, G.diff (G.pair f (y + w)) (G.pair f y) ⊆ Z (G.b w) := by
  have _ : Infinite M := hM.1
  have hR := G.definable_R
  have hu (x : M) : x ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ x)
  -- the elements `z` such that `z` and `ω` map `π` to the same element
  let E (ω π : M) : Set M := {z | ∃ s, ((ω, π), s) ∈ G.R ∧ ((z, π), s) ∈ G.R}
  have hE (ω π : M) : (E ω π).encard ≤ (G.N * G.N : ℕ) :=
    encard_exists_le (G.encard_add_le ω π) fun s => G.encard_fst_le π s
  have hEd : L'.DefinableOver (univ : Set M) fun q : (M × M) × M => q.2 ∈ E q.1.1 q.1.2 := by
    refine .exists_elem (.and ?_ ?_)
    · exact DefinableOver.comp hR (g := fun q : ((M × M) × M) × M => (q.1.1, q.2)) (by fun_prop)
    · exact DefinableOver.comp hR (g := fun q : ((M × M) × M) × M => ((q.1.2, q.1.1.2), q.2))
        (by fun_prop)
  let Z (ω : M) : Set M := {z | {π | z ∈ E ω π}.Infinite}
  have hZ (ω : M) : (Z ω).Finite := by
    by_contra hinf
    let g := Set.Infinite.natEmbedding _ hinf
    have h₁ (i : Fin (G.N * G.N + 1)) : ∀ᶠ π in cofinite, (g i : M) ∈ E ω π := by
      refine (hM.eventually_or ?_).resolve_right fun h => (g i).2 (by simpa using h)
      exact hEd.comp (g := fun π : M => ((ω, π), (g i : M))) (by fun_prop (disch := apply hu))
    obtain ⟨π, hπ⟩ := (eventually_all.2 h₁).exists
    refine Set.encard_gt_iff_exists_fin.2 ⟨fun i : Fin (G.N * G.N + 1) => (g i : M),
      fun i j hij h => ?_, hπ⟩ (hE ω π)
    exact hij (Fin.ext (g.injective (Subtype.ext h)))
  -- a bound for the number of the elements `π` for the other elements `z`
  obtain ⟨N₁, hN₁⟩ := hM.exists_encard_le_or (S := fun c : Fin 2 → M => {π | c 1 ∈ E (c 0) π})
    (.ofPred (hEd.comp (g := fun p : (Fin 2 → M) × M => ((p.1 0, p.2), p.1 1)) (by fun_prop)))
  have hN₁' (ω z : M) (hz : z ∉ Z ω) : {π | z ∈ E ω π}.encard ≤ N₁ := by
    refine (hN₁ ![ω, z]).resolve_right fun h => hz ?_
    have h₂ : {π | z ∈ E ω π}ᶜ.Finite := finite_of_encard_le_coe h
    exact h₂.infinite_compl.mono (by rw [compl_compl])
  -- for given `ω` and `π` there are finitely many `π'` that are not good
  have hbad (ω π : M) : {π' | ∃ z, (z ∈ E ω π ∧ z ∉ Z ω) ∧ z ∈ E ω π'}.encard ≤
      (G.N * G.N * N₁ : ℕ) := by
    refine (encard_le_encard ?_).trans (encard_exists_le (P := fun z => z ∈ E ω π)
      (Q := fun z π' => z ∉ Z ω ∧ z ∈ E ω π') (hE ω π) fun z => ?_)
    · rintro π' ⟨z, ⟨h, h'⟩, h''⟩
      exact ⟨z, h, h', h''⟩
    · by_cases hz : z ∈ Z ω
      · simp [hz]
      · have h : {π' | z ∉ Z ω ∧ z ∈ E ω π'} ⊆ {π' | z ∈ E ω π'} := fun π' h => h.2
        exact (encard_le_encard h).trans (hN₁' ω z hz)
  -- it is enough that one of the elements `f` satisfies this condition
  let Bad (f w y : K) : Prop :=
    ∃ z, (z ∈ E (G.b w) (G.a y) ∧ z ∉ Z (G.b w)) ∧ z ∈ E (G.b w) (G.a (y + f))
  suffices h : ∃ f : K, v f < 1 ∧ ∀ᶠ w in ballFilter K, ∀ᶠ y in ballFilter K, ¬ Bad f w y by
    obtain ⟨f, hf, h⟩ := h
    refine ⟨f, hf, Z, hZ, ?_⟩
    filter_upwards [h, eventually_ball] with w hw hw'
    filter_upwards [hw, eventually_ball] with y hy hy' z hz
    by_contra hz'
    refine hy ⟨z, ⟨⟨_, G.add_mem w y hw' hy', hz.1⟩, hz'⟩, G.a (y + w + f), ?_, hz.2⟩
    have h₁ := G.add_mem w (y + f) hw' (v.map_add_lt hy' hf)
    rwa [show y + f + w = y + w + f by ring] at h₁
  by_contra! hn
  have hBad (f : K) : Def[K] fun p : K × K => Bad f p.1 p.2 := by
    have h₁ : L'.DefinableOver (univ : Set M) fun q : Fin 3 → M =>
        ∃ z, (z ∈ E (q 0) (q 1) ∧ z ∉ Z (q 0)) ∧ z ∈ E (q 0) (q 2) := by
      refine .exists_elem (.and (.and ?_ (.not ?_)) ?_)
      · exact hEd.comp (g := fun p : (Fin 3 → M) × M => ((p.1 0, p.1 1), p.2)) (by fun_prop)
      · exact hM.definableOver_infinite_elem (P := fun (p : (Fin 3 → M) × M) π => p.2 ∈ E (p.1 0) π)
          (hEd.comp (g := fun p : ((Fin 3 → M) × M) × M => ((p.1.1 0, p.2), p.1.2)) (by fun_prop))
      · exact hEd.comp (g := fun p : (Fin 3 → M) × M => ((p.1 0, p.1 2), p.2)) (by fun_prop)
    have ha := G.definable_a
    have hb := G.definable_b
    have hf : f ∈ valLang.dcl K (univ : Set K) := (valLang.dcl K).le_closure _ (mem_univ f)
    exact (def_of_definable (L' := L') h₁).comp
      (g := fun p : K × K => ![G.b p.1, G.a p.2, G.a (p.2 + f)]) (.vecCons (hb.comp .fst)
        (.vecCons (ha.comp .snd) (.vecCons (ha.comp (by fun_prop (disch := assumption)))
          .vecEmpty)))
  -- otherwise we take more elements than the bound
  have hinf : {f : K | v f < 1}.Infinite := infinite_of_eventually_ball eventually_ball
  let g := Set.Infinite.natEmbedding _ hinf
  have h₁ (i : Fin (G.N * G.N * N₁ + 1)) : ∀ᶠ w in ballFilter K, ∀ᶠ y in ballFilter K,
      Bad (g i : K) w y := by
    have h₂ (w : K) : Def[K] fun y => Bad (g i : K) w y :=
      (hBad _).comp (.prodMk (.const_sort w) .id)
    exact ((frequently_ball_iff (def_frequently_ball (hBad _))).1 (hn (g i) (g i).2)).mono
      fun w hw => (frequently_ball_iff (h₂ w)).1 hw
  obtain ⟨w, hw⟩ := (eventually_all.2 h₁).exists
  obtain ⟨y, hy, hy'⟩ := ((eventually_all.2 hw).and eventually_ball).exists
  refine Set.encard_gt_iff_exists_fin.2 ⟨fun i : Fin (G.N * G.N * N₁ + 1) => G.a (y + (g i : K)),
    fun i j hij h => ?_, hy⟩ (hbad (G.b w) (G.a y))
  have h₂ := G.injOn_a (v.map_add_lt hy' (g i).2) (v.map_add_lt hy' (g j).2) h
  exact hij (Fin.ext (g.injective (Subtype.ext (add_left_cancel h₂))))

/-- **The set `diff` represents the difference.** For a suitable element `f` of the ball and almost
all `w`, the set `diff` for the pairs of `y + w` and `y` is the same for almost all `y`. -/
theorem exists_difference [IsInduced K L' M] [IsSort valLang K M] (hM : L'.IsStronglyMinimal M) :
    ∃ f : K, v f < 1 ∧ ∃ D : K → Set M, ∀ᶠ w in ballFilter K, ∀ᶠ y in ballFilter K,
      G.diff (G.pair f (y + w)) (G.pair f y) = D w := by
  obtain ⟨f, hf, Z, hZ, h⟩ := G.exists_diff_subset hM
  refine ⟨f, hf, fun w => {z | ∀ᶠ y in ballFilter K, z ∈ G.diff (G.pair f (y + w)) (G.pair f y)},
    h.mono fun w hw => ?_⟩
  have h₁ : ∀ᶠ y in ballFilter K, ∀ z ∈ Z (G.b w), (z ∈ G.diff (G.pair f (y + w)) (G.pair f y) ↔
      ∀ᶠ y in ballFilter K, z ∈ G.diff (G.pair f (y + w)) (G.pair f y)) := by
    refine (eventually_all_finite (hZ _)).2 fun z _ => ?_
    have h₂ : Def[K] fun y => z ∈ G.diff (G.pair f (y + w)) (G.pair f y) := by
      have hp := G.def_pair f
      refine (def_of_definable (L' := L') (G.definableOver_diff G.definable_R)).comp
        (g := fun y => ((G.pair f (y + w), G.pair f y), z)) (.prodMk (.prodMk (hp.comp ?_) hp)
          (.const_sort z))
      exact .add .id (.const_sort w)
    rcases eventually_ball_or h₂ with h₃ | h₃
    · exact h₃.mono fun y hy => iff_of_true hy h₃
    · refine h₃.mono fun y hy => iff_of_false hy fun h₄ => ?_
      obtain ⟨y', hy', hy''⟩ := (h₃.and h₄).exists
      exact hy' hy''
  filter_upwards [hw, h₁] with y hy hy'
  ext z
  constructor
  · exact fun hz => (hy' z (hy hz)).1 hz
  · intro hz
    obtain ⟨y', h₂, h₃⟩ := (hw.and (hz : ∀ᶠ y in ballFilter K, _)).exists
    exact (hy' z (h₂ h₃)).2 hz

end BallLabels

end P0021
