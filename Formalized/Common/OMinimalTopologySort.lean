module

public import Formalized.Common.OMinimalDim
public import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Dimension.Frontier
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Cell.Connected
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.TopologySupplement

/-!
# The topology of sorts with coordinates

Let `M` be an o-minimal expansion of a nonempty dense linear order without endpoints, and let `Y` be
a sort with coordinates (`FirstOrder.Language.HasCoordinates`), that is, a copy of a definable
subset of a power `Mⁿ`. The order topology of `M` gives a topology on `Mⁿ` and on `Y`
(`FirstOrder.Language.coordTopology`). It depends on the choice of the coordinates, but the
following facts hold for every choice.

* `FirstOrder.Language.exists_finite_connected_cover`: every definable subset of `Y` is a finite
  union of definably connected sets (`FirstOrder.Language.IsDefinablyConnectedSet`).
* `FirstOrder.Language.dimension_diff_interior_lt`: almost every point of a definable set is an
  interior point: the other points form a set of smaller dimension than `Y`.
* `FirstOrder.Language.IsDefinableSetOver.setOf_mem_interior`: in a definable family of sets `Γ y`,
  the condition that `y` is an interior point of `Γ y` is definable.
* `FirstOrder.Language.exists_large_continuousAt`: let `f (y, z)` be a definable map. For almost all
  `y`, the map `f (·, z)` is continuous at `y` for almost all `z`.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open Set Filter
open scoped Topology

universe w w' w''

namespace FirstOrder.Language

open TauCeti (OMinimalStructure)

variable (L : Language) (M : Type w) [LinearOrder M] [L.Structure M]

/-- The topology of a space with coordinates: the space is regarded as a subset of a power of `M`
with the order topology of `M`. -/
@[reducible] noncomputable def coordTopology (Y : Type*) [PlotSpace L M Y] [HasCoordinates L M Y] :
    TopologicalSpace Y :=
  letI := Preorder.topology M
  TopologicalSpace.induced (coordinates L M Y) inferInstance

/-- A subset `C` of a space with coordinates is definably connected if every definable set that is
open and closed in `C` and that meets `C` contains `C`. -/
def IsDefinablyConnectedSet {Y : Type*} [PlotSpace L M Y] [HasCoordinates L M Y] (C : Set Y) :
    Prop :=
  letI := coordTopology L M Y
  ∀ U : Set Y, L.IsDefinableSetOver (univ : Set M) U → (∀ y ∈ C, y ∈ U → U ∈ 𝓝[C] y) →
    (∀ y ∈ C, y ∉ U → Uᶜ ∈ 𝓝[C] y) → (C ∩ U).Nonempty → C ⊆ U

variable {L M} [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M]
  {Y : Type w'} [PlotSpace L M Y] [IsSort L M Y] [HasCoordinates L M Y]
  {Z : Type w''} [PlotSpace L M Z] [IsSort L M Z] [HasCoordinates L M Z]

/-- Every definable set is a finite union of definably connected sets. -/
theorem exists_finite_connected_cover {A : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A) :
    ∃ T : Finset (Set Y), (∀ C ∈ T, L.IsDefinablyConnectedSet M C) ∧ A = ⋃ C ∈ T, C := by
  classical
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  let := coordTopology L M Y
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  set c := coordinates L M Y
  have hsur {C : Set (Fin _ → M)} (hC : C ⊆ c '' A) : ∀ x ∈ C, ∃ y, c y = x := fun x hx => by
    obtain ⟨y, -, hy⟩ := hC hx
    exact ⟨y, hy⟩
  obtain ⟨𝒟, h𝒟, hsub⟩ := (L.oMinimalStructure M).exists_isCellDecomposition
    fun _ : Unit => hA.image_coordinates.definable_oMinimalStructure
  have hfin : {C ∈ 𝒟 | C ⊆ c '' A}.Finite := h𝒟.finite.subset (sep_subset _ _)
  refine ⟨hfin.toFinset.image fun C => c ⁻¹' C, fun C' hC' => ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
    obtain ⟨hC𝒟, hCA⟩ := hfin.mem_toFinset.1 hC
    obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC𝒟
    intro U hU hU₁ hU₂ hU₃
    -- The images of open subsets of the preimage of `C` are open in `C`.
    have hopen {W : Set Y} (hW : ∀ y ∈ c ⁻¹' C, y ∈ W → W ∈ 𝓝[c ⁻¹' C] y) :
        IsOpen (Subtype.val ⁻¹' (c '' W) : Set C) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro ⟨_, hyC⟩ ⟨y, hy, rfl⟩
      rw [preimage_coe_mem_nhds_subtype]
      have h₁ := hW y hyC hy
      rw [nhdsWithin, nhds_induced, ← comap_principal, ← comap_inf] at h₁
      obtain ⟨V, hV, hVW⟩ := mem_comap.1 h₁
      refine mem_of_superset (inter_mem hV self_mem_nhdsWithin) fun x hx => ?_
      obtain ⟨y', rfl⟩ := hsur hCA x hx.2
      exact mem_image_of_mem c (hVW hx.1)
    have h := hd.subset_or_subset (U := c '' U) (V := c '' Uᶜ)
      hU.image_coordinates.definable_oMinimalStructure (hopen hU₁)
      (hopen fun y hy hyU => hU₂ y hy hyU) (fun x hx => ?_) ?_
    · obtain ⟨y, hyC, hyU⟩ := hU₃
      obtain h | h := h
      · intro y' hy'
        exact (hc.mem_set_image).1 (h hy')
      · exact absurd hyU ((hc.mem_set_image).1 (h hyC))
    · obtain ⟨y, rfl⟩ := hsur hCA x hx
      by_cases hy : y ∈ U
      · exact .inl (mem_image_of_mem c hy)
      · exact .inr (mem_image_of_mem c hy)
    · exact ((disjoint_image_iff hc).2 disjoint_compl_right).mono inter_subset_right
        inter_subset_right
  · have h₁ : ⋃₀ {C ∈ 𝒟 | C ⊆ c '' A} = c '' A :=
      h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
    ext y
    have h₂ : y ∈ A ↔ c y ∈ ⋃₀ {C ∈ 𝒟 | C ⊆ c '' A} := by rw [h₁, hc.mem_set_image]
    refine h₂.trans ?_
    simp [mem_sUnion]

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [L.Structure M] [Nonempty M] in
/-- The open boxes around a point of `Mⁿ` form a basis of its neighbourhoods. -/
theorem exists_box_subset_of_mem_nhds [TopologicalSpace M] [OrderTopology M] {n : ℕ} {x : Fin n → M}
    {W : Set (Fin n → M)} (hW : W ∈ 𝓝 x) : ∃ a b : Fin n → M, (∀ i, a i < x i ∧ x i < b i) ∧
      ∀ z : Fin n → M, (∀ i, a i < z i ∧ z i < b i) → z ∈ W := by
  rw [nhds_pi, mem_pi'] at hW
  obtain ⟨I, t, ht, h⟩ := hW
  have h₁ (i : Fin n) : ∃ a b, (a < x i ∧ x i < b) ∧ Ioo a b ⊆ t i := by
    obtain ⟨p, hp, hp'⟩ := (nhds_basis_Ioo (x i)).mem_iff.1 (ht i)
    exact ⟨p.1, p.2, hp, hp'⟩
  choose a b hab h₂ using h₁
  exact ⟨a, b, hab, fun z hz => h fun i _ => h₂ i (hz i)⟩

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [L.Structure M] [Nonempty M] in
theorem box_mem_nhds [TopologicalSpace M] [OrderTopology M] {n : ℕ} {x a b : Fin n → M}
    (h : ∀ i, a i < x i ∧ x i < b i) : {z : Fin n → M | ∀ i, a i < z i ∧ z i < b i} ∈ 𝓝 x := by
  have h₁ := set_pi_mem_nhds finite_univ fun (i : Fin n) _ => Ioo_mem_nhds (h i).1 (h i).2
  refine mem_of_superset h₁ fun z hz i => hz i (mem_univ i)

/-- Almost every point of a definable set is an interior point. -/
theorem dimension_diff_interior_lt [Nonempty Y] {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) :
    letI := coordTopology L M Y
    L.dimension M (A \ interior A) < L.dimension M (univ : Set Y) := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  let := coordTopology L M Y
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  obtain h | hne := (Aᶜ).eq_empty_or_nonempty
  · obtain rfl := compl_empty_iff.1 h
    rw [interior_univ, sdiff_self, dimension_eq_bot_iff.2 rfl, bot_lt_iff_ne_bot, Ne,
      dimension_eq_bot_iff]
    exact univ_nonempty.ne_empty
  · -- A point of `A` that is not an interior point lies in the closure of the complement.
    have h₁ : coordinates L M Y '' (A \ interior A) ⊆
        closure (coordinates L M Y '' Aᶜ) \ coordinates L M Y '' Aᶜ := by
      rintro _ ⟨y, ⟨hyA, hy⟩, rfl⟩
      refine ⟨mem_closure_iff_nhds.2 fun W hW => ?_, fun h => (hc.mem_set_image).1 h hyA⟩
      by_contra! h
      refine hy (mem_interior_iff_mem_nhds.2 ?_)
      rw [nhds_induced]
      refine ⟨W, hW, fun y' hy' => ?_⟩
      by_contra hyA'
      exact (h ▸ ⟨hy', mem_image_of_mem _ hyA'⟩ : coordinates L M Y y' ∈ (∅ : Set _))
    refine ((OMinimalStructure.dim_mono h₁).trans_lt (OMinimalStructure.dim_closure_diff_lt ?_
      (hne.image _))).trans_le (dimension_mono (subset_univ _))
    exact (IsDefinableSetOver.image_coordinates (A := Aᶜ) hA.not).definable_oMinimalStructure

/-- In a definable family of sets `Γ y`, the condition that `y` is an interior point of `Γ y` is
definable. -/
theorem IsDefinableSetOver.setOf_mem_interior {Γ : Y → Y → Prop}
    (hΓ : L.DefinableOver (univ : Set M) fun p : Y × Y => Γ p.1 p.2) :
    letI := coordTopology L M Y
    L.IsDefinableSetOver (univ : Set M) {y | y ∈ interior {z | Γ y z}} := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  let := coordTopology L M Y
  have hc := definableOver_coordinates (L := L) (M := M) (Y := Y)
  set c := coordinates L M Y
  have h (y : Y) : y ∈ interior {z | Γ y z} ↔ ∃ a b : Fin _ → M, (∀ i, a i < c y i ∧ c y i < b i) ∧
      ∀ z, (∀ i, a i < c z i ∧ c z i < b i) → Γ y z := by
    rw [mem_interior_iff_mem_nhds, nhds_induced, mem_comap]
    constructor
    · rintro ⟨W, hW, h⟩
      obtain ⟨a, b, hab, h'⟩ := exists_box_subset_of_mem_nhds hW
      exact ⟨a, b, hab, fun z hz => h (h' _ hz)⟩
    · rintro ⟨a, b, hab, h⟩
      refine ⟨{x | ∀ i, a i < x i ∧ x i < b i}, box_mem_nhds hab, fun z hz => h z hz⟩
  refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun y => propext (h y))).mpr ?_
  refine .exists_tuple (.exists_tuple (.and ?_ (.forall_sort (.imp ?_ ?_))))
  · fun_prop
  · fun_prop
  · exact hΓ.comp (g := fun p : ((Y × (Fin _ → M)) × (Fin _ → M)) × Y => (p.1.1.1, p.2))
      (by fun_prop)

/-- The inverse of an injective definable map between sorts is definable. -/
theorem definableOver_invFun {X : Type*} [PlotSpace L M X] [IsSort L M X] [Nonempty Y] {c : Y → X}
    (hc : Function.Injective c) (hc' : L.DefinableOver (univ : Set M) c) :
    L.DefinableOver (univ : Set M) (Function.invFun c) := by
  classical
  have h (p : X × Y) : Function.invFun c p.1 = p.2 ↔
      c p.2 = p.1 ∨ (¬ ∃ y, c y = p.1) ∧ Classical.choice ‹Nonempty Y› = p.2 := by
    by_cases h : ∃ y, c y = p.1
    · obtain ⟨y, hy⟩ := h
      rw [← hy, Function.leftInverse_invFun hc y]
      constructor
      · rintro rfl
        exact .inl rfl
      · rintro (h | ⟨h, -⟩)
        · exact (hc h).symm
        · exact (h ⟨y, rfl⟩).elim
    · rw [Function.invFun_neg h]
      exact ⟨fun h' => .inr ⟨h, h'⟩, fun h' => (h'.resolve_left fun h' => h ⟨_, h'⟩).2⟩
  refine .of_graph_sort ((congrArg (L.DefinableOver (univ : Set M))
    (funext fun p => propext (h p))).mpr ?_)
  refine .or (.eq_sort (hc'.comp .snd) .fst) (.and (.not (.exists_sort ?_)) (by fun_prop))
  exact .eq_sort (hc'.comp .snd) (by fun_prop)

/-- The theorem `exists_large_continuousAt` in terms of coordinates. -/
theorem exists_large_continuousWithinAt [TopologicalSpace M] [OrderTopology M] [Nonempty Y]
    [Nonempty Z] {W : Type*} [PlotSpace L M W] {m n k : ℕ} {c : Y → Fin m → M}
    (hc : Function.Injective c) (hc' : L.DefinableOver (univ : Set M) c) {d : Z → Fin n → M}
    (hd : Function.Injective d) (hd' : L.DefinableOver (univ : Set M) d) {e : W → Fin k → M}
    (he : L.DefinableOver (univ : Set M) e) {f : Y × Z → W} (hf : L.DefinableOver (univ : Set M) f)
    {p q : ℕ} (hp : (L.oMinimalStructure M).dim (range c) = p)
    (hq : (L.oMinimalStructure M).dim (range d) = q) :
    ∃ D : Set (Fin m → M), L.IsDefinableSetOver (univ : Set M) D ∧
      (L.oMinimalStructure M).dim D < p ∧ ∀ y, c y ∉ D → ∃ P : Set (Fin n → M),
        L.IsDefinableSetOver (univ : Set M) P ∧ (L.oMinimalStructure M).dim P < q ∧
          ∀ z, d z ∉ P →
            ContinuousWithinAt (fun x => e (f (Function.invFun c x, z))) (range c) (c y) := by
  -- The map `f` in coordinates.
  let F : (Fin (m + n) → M) → Fin k → M := fun z =>
    e (f (Function.invFun c (z ∘ Fin.castAdd n), Function.invFun d (z ∘ Fin.natAdd m)))
  let A : Set (Fin (m + n) → M) := {z | z ∘ Fin.castAdd n ∈ range c ∧ z ∘ Fin.natAdd m ∈ range d}
  have hA : L.IsDefinableSetOver (univ : Set M) A := by
    refine .and (.exists_sort ?_) (.exists_sort ?_)
    · exact .eq_tuple (hc'.comp .snd) (by fun_prop)
    · exact .eq_tuple (hd'.comp .snd) (by fun_prop)
  have hF : L.DefinableOver (univ : Set M) F :=
    he.comp (hf.comp (.prodMk ((definableOver_invFun hc hc').comp (by fun_prop))
      ((definableOver_invFun hd hd').comp (by fun_prop))))
  have hmem (y : Y) (z : Z) : Fin.append (c y) (d z) ∈ A :=
    ⟨⟨y, funext fun i => (Fin.append_left _ _ i).symm⟩,
      ⟨z, funext fun i => (Fin.append_right _ _ i).symm⟩⟩
  obtain ⟨B, hBA, hB, hBd, hBc⟩ :=
    (hF.definableMapOn_oMinimalStructure hA).exists_dim_lt_continuousWithinAt
      ⟨_, hmem (Classical.arbitrary Y) (Classical.arbitrary Z)⟩
  have hAd : (L.oMinimalStructure M).dim A = p + q := by
    rw [← hp, ← hq, ← OMinimalStructure.dim_image_appendEquiv_prod]
    congr 1
    ext z
    rw [Equiv.image_eq_preimage_symm]
    rfl
  rw [hAd] at hBd
  refine ⟨{x | (L.oMinimalStructure M).dim {w : Fin n → M | Fin.append x w ∈ B} = q}, ?_, ?_,
    fun y hy => ⟨{w | Fin.append (c y) w ∈ B}, ?_, ?_, fun z hz => ?_⟩⟩
  · exact definable_oMinimalStructure_iff_definableOver.1
      (OMinimalStructure.definable_setOf_dim_fiber_eq hB q)
  · by_contra! h
    have h₁ := OMinimalStructure.dim_sep_dim_fiber_eq hB (q : WithBot ℕ∞)
    refine hBd.not_ge ((add_le_add h le_rfl).trans ?_)
    rw [← h₁]
    exact OMinimalStructure.dim_mono (sep_subset _ _)
  · exact definable_oMinimalStructure_iff_definableOver.1 (hB.preimage_append (c y))
  · refine lt_of_le_of_ne ?_ hy
    rw [← hq]
    refine OMinimalStructure.dim_mono fun w hw => ?_
    have h₁ := (hBA hw).2
    rwa [show Fin.append (c y) w ∘ Fin.natAdd m = w from
      funext fun i => Fin.append_right _ _ i] at h₁
  · have h₁ := hBc _ ⟨hmem y z, hz⟩
    have h₂ : Continuous fun x : Fin m → M => Fin.append x (d z) :=
      (Fin.continuous_append m n).comp (Continuous.prodMk_left (d z))
    have h₃ : MapsTo (fun x => Fin.append x (d z)) (range c) A := by
      rintro _ ⟨y', rfl⟩
      exact hmem y' z
    have h₄ := ContinuousWithinAt.comp (x := c y) (f := fun x => Fin.append x (d z)) h₁
      h₂.continuousWithinAt h₃
    refine (congrArg (ContinuousWithinAt · (range c) (c y)) (funext fun x => ?_)).mp h₄
    have h₅ : Fin.append x (d z) ∘ Fin.castAdd n = x := funext fun i => Fin.append_left _ _ i
    have h₆ : Fin.append x (d z) ∘ Fin.natAdd m = d z := funext fun i => Fin.append_right _ _ i
    simp only [Function.comp_apply, F, h₅, h₆, Function.leftInverse_invFun hd z]

/-- **Generic continuity in one variable.** Let `f` be a definable map of two variables. For almost
all `y`, the map `f (·, z)` is continuous at `y` for almost all `z`. -/
theorem exists_large_continuousAt [Nonempty Y] [Nonempty Z] {W : Type*} [PlotSpace L M W]
    [HasCoordinates L M W] {f : Y × Z → W} (hf : L.DefinableOver (univ : Set M) f) :
    letI := coordTopology L M Y
    letI := coordTopology L M W
    ∃ V : Set Y, L.IsDefinableSetOver (univ : Set M) V ∧
      L.dimension M Vᶜ < L.dimension M (univ : Set Y) ∧ ∀ y ∈ V, ∃ P : Set Z,
        L.IsDefinableSetOver (univ : Set M) P ∧ L.dimension M P < L.dimension M (univ : Set Z) ∧
          ∀ z ∉ P, ContinuousAt (fun y' => f (y', z)) y := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  let := coordTopology L M Y
  let := coordTopology L M W
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  have hc' := definableOver_coordinates (L := L) (M := M) (Y := Y)
  have hd := coordinates_injective (L := L) (M := M) (Y := Z)
  have hd' := definableOver_coordinates (L := L) (M := M) (Y := Z)
  obtain ⟨_, hdY⟩ := exists_dimension_eq L M Y
  obtain ⟨p, -, hp⟩ := hdY univ univ_nonempty
  obtain ⟨_, hdZ⟩ := exists_dimension_eq L M Z
  obtain ⟨q, -, hq⟩ := hdZ univ univ_nonempty
  obtain ⟨D, hD, hDd, h⟩ := exists_large_continuousWithinAt hc hc' hd hd'
    (definableOver_coordinates (L := L) (M := M) (Y := W)) hf (p := p) (q := q)
    (by rw [← image_univ]; exact hp) (by rw [← image_univ]; exact hq)
  refine ⟨{y | coordinates L M Y y ∉ D}, .not (hD.comp hc'), ?_, fun y hy => ?_⟩
  · rw [hp]
    refine lt_of_le_of_lt (OMinimalStructure.dim_mono ?_) hDd
    rintro _ ⟨y, hy, rfl⟩
    exact not_not.1 hy
  · obtain ⟨P, hP, hPd, h⟩ := h y hy
    refine ⟨{z | coordinates L M Z z ∈ P}, hP.comp hd', ?_, fun z hz => ?_⟩
    · rw [hq]
      refine lt_of_le_of_lt (OMinimalStructure.dim_mono ?_) hPd
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    · have h₁ : Tendsto (coordinates L M Y) (𝓝 y)
          (𝓝[range (coordinates L M Y)] (coordinates L M Y y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y' => mem_range_self y'⟩
        rw [nhds_induced]
        exact tendsto_comap
      rw [ContinuousAt, nhds_induced (coordinates L M W), tendsto_comap_iff]
      have h₂ := (h z hz).tendsto.comp h₁
      simpa only [Function.comp_def, Function.leftInverse_invFun hc _] using h₂

end FirstOrder.Language
