module

public import Formalized.Common.OMinimalDim
import Formalized.Common.OMinimalTopologySort
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Cell.Chart
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.OneVariable

/-!
# Definable maps with finite fibres

Let `M` be an o-minimal expansion of a nonempty dense linear order without endpoints, let `A` be a
definable subset of a sort `Y` with coordinates, and let `f : Y → Z` be a definable map to an
arbitrary sort `Z`. If all fibres of `f` on `A` have dimension at most `k`, then there is a
definable subset `A'` of `A` with `dim A ≤ dim A' + k` such that all fibres of `f` on `A'` are
finite (`FirstOrder.Language.exists_finite_fibers`). So the dimension of a set in a sort `Z`, which
may be a quotient, can be defined by definable maps with finite fibres. No choice of representatives
in the quotient is necessary.

The proof uses the slices `{y ∈ A | y j = t}` of `A`. If one of them has large dimension, and the
fibres of `f` on it have dimension at most `k - 1`, then we use induction. Otherwise almost every
point `x` of `A` has the property that for all `j` the slice of the fibre of `x` through `x` in the
direction `j` has the dimension `k`. In every fibre there are only finitely many such points.

We also show that a definable set of dimension `d` contains the image of an open box in `M ^ d`
under an injective definable map (`FirstOrder.Language.exists_box_injOn`).
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open Set
open scoped Topology

universe w w' w''

namespace FirstOrder.Language

open TauCeti (OMinimalStructure)

variable {L : Language} {M : Type w} [LinearOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
  [Nonempty M] {Y : Type w'} [PlotSpace L M Y] [IsSort L M Y] [HasCoordinates L M Y]

/-- The dimension can be computed with arbitrary coordinates. -/
theorem dimension_eq_dim_image {n : ℕ} {c : Y → Fin n → M} (hc : Function.Injective c)
    (hc' : L.DefinableOver (univ : Set M) c) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) :
    letI := Preorder.topology M
    L.dimension M A = (L.oMinimalStructure M).dim (c '' A) := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have hcA : L.IsDefinableSetOver (univ : Set M) (c '' A) :=
    .exists_sort (.and (hA.comp .snd) (.eq_tuple (hc'.comp .snd) .fst))
  rw [← dimension_image_of_injOn hc' hA hc.injOn, dimension]
  exact OMinimalStructure.dim_image_of_injOn
    ((definableOver_coordinates (L := L) (M := M)).definableMapOn_oMinimalStructure hcA)
    (coordinates_injective (L := L) (M := M)).injOn

theorem dimension_le_natCast {n : ℕ} {A : Set (Fin n → M)}
    (hA : L.IsDefinableSetOver (univ : Set M) A) : L.dimension M A ≤ n := by
  let := Preorder.topology M
  rw [dimension_eq_dim_image (c := fun x => x) (fun _ _ h => h) .id hA]
  exact OMinimalStructure.dim_le _ _

/-- An open box in `M ^ d` has dimension `d`. -/
theorem dimension_box {d : ℕ} {a b : Fin d → M} (h : ∀ i, a i < b i) :
    L.dimension M {x : Fin d → M | ∀ i, a i < x i ∧ x i < b i} = d := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have hD : L.IsDefinableSetOver (univ : Set M) {x : Fin d → M | ∀ i, a i < x i ∧ x i < b i} :=
    .forall_finite fun i => by fun_prop
  rw [dimension_eq_dim_image (c := fun x => x) (fun _ _ h => h) .id hD, image_id',
    OMinimalStructure.dim_eq_iff_nonempty_interior]
  choose x hx using fun i => exists_between (h i)
  refine ⟨x, mem_interior_iff_mem_nhds.2 ?_⟩
  have h₁ := set_pi_mem_nhds finite_univ fun (i : Fin d) _ => Ioo_mem_nhds (hx i).1 (hx i).2
  exact Filter.mem_of_superset h₁ fun z hz i => hz i (mem_univ i)

/-- The dimension of a definable subset of the line is at most `1`. -/
theorem dimension_line_le {A : Set M} (hA : L.IsDefinableSetOver (univ : Set M) A) :
    L.dimension M A ≤ 1 := by
  let := Preorder.topology M
  rw [dimension_eq_dim_image (c := fun x (_ : Fin 1) => x) (fun _ _ h => congrFun h 0)
    (by fun_prop) hA]
  exact OMinimalStructure.dim_le _ _

/-- A definable subset of the line of dimension at most `0` is finite. -/
theorem finite_of_dimension_line_le_zero {A : Set M} (hA : L.IsDefinableSetOver (univ : Set M) A)
    (h : L.dimension M A ≤ 0) : A.Finite := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have h₁ : (L.oMinimalStructure M).Definable 1 {x | x 0 ∈ A} :=
    DefinableOver.definable_oMinimalStructure (hA.comp (.apply 0))
  refine h₁.finite_of_interior_eq_empty (not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ => ?_)
  rw [dimension_eq_dim_image (c := fun x (_ : Fin 1) => x) (fun _ _ h => congrFun h 0)
    (by fun_prop) hA] at h
  have h₂ : (L.oMinimalStructure M).dim ((fun x (_ : Fin 1) => x) '' A) = (1 : ℕ) := by
    refine OMinimalStructure.dim_eq_iff_nonempty_interior.2 ⟨fun _ => x, ?_⟩
    rw [mem_interior_iff_mem_nhds] at hx ⊢
    refine Filter.mem_of_superset ((continuous_apply (0 : Fin 1)).continuousAt.preimage_mem_nhds
      (x := fun _ => x) hx) fun y hy => ⟨y 0, hy, ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
  rw [h₂] at h
  exact absurd h (by exact_mod_cast Nat.not_succ_le_zero 0)

/-- A definable set of dimension `d` contains the image of an open box in `M ^ d` under an injective
definable map. -/
theorem exists_box_injOn {A : Set Y} {d : ℕ} (hd : L.dimension M A = d) :
    ∃ (a b : Fin d → M) (g : (Fin d → M) → Y), (∀ i, a i < b i) ∧
      L.DefinableOver (univ : Set M) g ∧ MapsTo g {x | ∀ i, a i < x i ∧ x i < b i} A ∧
        InjOn g {x | ∀ i, a i < x i ∧ x i < b i} := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  have hc' := definableOver_coordinates (L := L) (M := M) (Y := Y)
  have hne : A.Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := M), hd]
    exact WithBot.coe_ne_bot
  obtain ⟨d', hd', C, hCA, hC⟩ := OMinimalStructure.exists_dim_eq_natCast
    (S := L.oMinimalStructure M) (hne.image (coordinates L M Y))
  obtain rfl : d' = d := by exact_mod_cast hd'.symm.trans hd
  set c := coordinates L M Y
  -- The cell `C` is a graph over an open subset of `M ^ d`, and this set contains a box.
  obtain ⟨ι, -, hU, hUo, g₀, -, -, hg₀⟩ := hC.exists_isOpen_image_comp
  have hCD := definable_oMinimalStructure_iff_definableOver.1 hC.definable
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  obtain ⟨a, b, hab, hbox⟩ := exists_box_subset_of_mem_nhds (hUo.mem_nhds hu₀)
  obtain ⟨y₀, -⟩ := hne
  have h₁ : ∀ x : Fin d' → M, ∃ y, ((∀ i, a i < x i ∧ x i < b i) ∧ c y ∈ C ∧ c y ∘ ι = x) ∨
      (¬ (∀ i, a i < x i ∧ x i < b i) ∧ y = y₀) := by
    intro x
    by_cases hx : ∀ i, a i < x i ∧ x i < b i
    · obtain ⟨w, hw, hwx⟩ := hbox x hx
      obtain ⟨y, -, rfl⟩ := hCA hw
      exact ⟨y, .inl ⟨hx, hw, hwx⟩⟩
    · exact ⟨y₀, .inr ⟨hx, rfl⟩⟩
  choose g hg using h₁
  have h₂ {x : Fin d' → M} (hx : ∀ i, a i < x i ∧ x i < b i) : c (g x) ∈ C ∧ c (g x) ∘ ι = x :=
    ((hg x).resolve_right fun h => h.1 hx).2
  refine ⟨a, b, g, fun i => (hab i).1.trans (hab i).2, .of_graph_sort ?_, fun x hx => ?_,
    fun x hx x' hx' h => ?_⟩
  · have h₃ (p : (Fin d' → M) × Y) : g p.1 = p.2 ↔
        ((∀ i, a i < p.1 i ∧ p.1 i < b i) ∧ c p.2 ∈ C ∧ c p.2 ∘ ι = p.1) ∨
          (¬ (∀ i, a i < p.1 i ∧ p.1 i < b i) ∧ p.2 = y₀) := by
      refine ⟨fun h => h ▸ hg p.1, ?_⟩
      rintro (⟨hx, hy, hyx⟩ | ⟨hx, hy⟩)
      · refine hc ?_
        rw [← hg₀ _ (h₂ hx).1, ← hg₀ _ hy, (h₂ hx).2, hyx]
      · exact ((hg p.1).resolve_left fun h => hx h.1).2.trans hy.symm
    refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun p => propext (h₃ p))).mpr ?_
    have h₄ : L.DefinableOver (univ : Set M) fun p : (Fin d' → M) × Y =>
        ∀ i, a i < p.1 i ∧ p.1 i < b i := .forall_finite fun i => by fun_prop
    refine .or (.and h₄ (.and (hCD.comp (hc'.comp .snd)) (.eq_tuple ?_ .fst)))
      (.and h₄.not (.eq_sort .snd (.const_sort y₀)))
    exact .pi fun i => (DefinableOver.apply (ι i)).comp (hc'.comp .snd)
  · exact (hc.mem_set_image).1 (hCA (h₂ hx).1)
  · rw [← (h₂ hx).2, h, (h₂ hx').2]

variable {Z : Type w''} [PlotSpace L M Z] [IsSort L M Z]

/-- Let `F` be a definable set of dimension at most `k`, and let `c` be definable coordinates on
`F`. There are only finitely many points `x` of `F` such that for all `j` the slice of `F` through
`x` in the direction `j` has dimension `k`. -/
theorem finite_setOf_dimension_slice_eq {n : ℕ} {c : Y → Fin n → M} (hc : Function.Injective c)
    (hc' : L.DefinableOver (univ : Set M) c) {k : ℕ} {F : Set Y}
    (hF : L.IsDefinableSetOver (univ : Set M) F) (hk : L.dimension M F ≤ k) :
    {x | ∀ j, L.dimension M {y | y ∈ F ∧ c y j = c x j} = k}.Finite := by
  let C (j : Fin n) : Set M := {t | L.dimension M {y | y ∈ F ∧ c y j = t} = k}
  have hC (j : Fin n) : (C j).Finite := by
    have hΓ : L.DefinableOver (univ : Set M) fun p : M × Y => p.2 ∈ F ∧ c p.2 j = p.1 :=
      .and (hF.comp .snd) (.eq_sort ((DefinableOver.apply j).comp (hc'.comp .snd)) .fst)
    have hCj : L.IsDefinableSetOver (univ : Set M) (C j) := definableOver_dimension_eq hΓ k
    refine finite_of_dimension_line_le_zero hCj ?_
    obtain hem | hne := (C j).eq_empty_or_nonempty
    · rw [dimension_eq_bot_iff.2 hem]
      exact bot_le
    · obtain ⟨_, h⟩ := exists_dimension_eq L M M
      obtain ⟨m, -, hm⟩ := h (C j) hne
      obtain ⟨_, h'⟩ := exists_dimension_eq L M Y
      have h₁ := dimension_add_le_dimension_add hΓ (A := C j) (B := F) (e := k) (e' := 0)
        (fun t y h => h.1) (fun t ht => ht.ge) fun y _ => ?_
      · have h₂ := h₁.trans (add_le_add hk le_rfl)
        rw [hm] at h₂ ⊢
        have h₃ : m + k ≤ k + 0 := by exact_mod_cast h₂
        have h₄ : m = 0 := by omega
        rw [h₄, Nat.cast_zero]
      · rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) (c y j)]
        exact dimension_mono fun t ht => ht.2.symm
  refine ((Finite.pi' hC).preimage hc.injOn).subset fun x hx => ?_
  exact fun j => hx j

/-- One step in the proof of `exists_finite_fibers`: either `A` has a definable subset on which the
fibres have smaller dimension, and whose dimension is at least `dim A - 1`, or `A` has a definable
subset of the same dimension on which the fibres are finite. -/
theorem exists_slice_or_finite_fibers {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f) {k : ℕ}
    {A : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A)
    (hk : ∀ z, L.dimension M {y | y ∈ A ∧ f y = z} ≤ k) :
    (∃ A₁ ⊆ A, L.IsDefinableSetOver (univ : Set M) A₁ ∧ A₁.Nonempty ∧
      L.dimension M A ≤ L.dimension M A₁ + 1 ∧ ∀ z, L.dimension M {y | y ∈ A₁ ∧ f y = z} < k) ∨
    ∃ A' ⊆ A, L.IsDefinableSetOver (univ : Set M) A' ∧ (∀ z, {y | y ∈ A' ∧ f y = z}.Finite) ∧
      L.dimension M A ≤ L.dimension M A' := by
  classical
  obtain rfl | hne := A.eq_empty_or_nonempty
  · exact .inr ⟨∅, subset_rfl, hA, fun z => by simp, le_rfl⟩
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  have hc' := definableOver_coordinates (L := L) (M := M) (Y := Y)
  set c := coordinates L M Y
  obtain ⟨_, hdimY⟩ := exists_dimension_eq L M Y
  let B (j) : Set Y :=
    {x | x ∈ A ∧ L.dimension M {y | (y ∈ A ∧ f y = f x) ∧ c y j = c x j} ≠ k}
  have hB (j) : L.IsDefinableSetOver (univ : Set M) (B j) := by
    refine .and hA (.not (definableOver_dimension_eq (Y := Y) (Z := Y)
      (Γ := fun x y => (y ∈ A ∧ f y = f x) ∧ c y j = c x j) ?_ k))
    refine .and (.and (hA.comp .snd) (.eq_sort (hf.comp .snd) (hf.comp .fst))) (.eq_sort ?_ ?_)
    · exact (DefinableOver.apply j).comp (hc'.comp .snd)
    · exact (DefinableOver.apply j).comp (hc'.comp .fst)
  have hslice (j) (t : M) : L.IsDefinableSetOver (univ : Set M) {x | x ∈ B j ∧ c x j = t} :=
    .and (hB j) (.eq_sort ((DefinableOver.apply j).comp hc') (.const_sort t))
  by_cases h : ∃ j t, {x | x ∈ B j ∧ c x j = t}.Nonempty ∧
      L.dimension M A ≤ L.dimension M {x | x ∈ B j ∧ c x j = t} + 1
  · obtain ⟨j, t, h₁, h₂⟩ := h
    refine .inl ⟨{x | x ∈ B j ∧ c x j = t}, fun x hx => hx.1.1, hslice j t, h₁, h₂, fun z => ?_⟩
    obtain hem | ⟨x, ⟨⟨hxA, hx⟩, hxt⟩, hxz⟩ :=
      {y | y ∈ {x | x ∈ B j ∧ c x j = t} ∧ f y = z}.eq_empty_or_nonempty
    · rw [dimension_eq_bot_iff.2 hem]
      exact WithBot.bot_lt_coe _
    · have h₃ : L.dimension M {y | (y ∈ A ∧ f y = f x) ∧ c y j = c x j} ≤ k :=
        (dimension_mono (sep_subset _ _)).trans (hk (f x))
      refine lt_of_le_of_lt (dimension_mono fun y hy => ?_) (lt_of_le_of_ne h₃ hx)
      exact ⟨⟨hy.1.1.1, hy.2.trans hxz.symm⟩, hy.1.2.trans hxt.symm⟩
  · push Not at h
    obtain ⟨d, -, hd⟩ := hdimY A hne
    have hBd (j) : L.dimension M (B j) < L.dimension M A := by
      obtain hem | ⟨x, hx⟩ := (B j).eq_empty_or_nonempty
      · rw [dimension_eq_bot_iff.2 hem, hd]
        exact WithBot.bot_lt_coe _
      have hnat (t : M) (ht : {x | x ∈ B j ∧ c x j = t}.Nonempty) :
          ∃ m : ℕ, L.dimension M {x | x ∈ B j ∧ c x j = t} = m ∧ m + 1 < d := by
        obtain ⟨m, -, hm⟩ := hdimY _ ht
        have h₁ := h j t ht
        rw [hm, hd] at h₁
        exact ⟨m, hm, by exact_mod_cast h₁⟩
      obtain ⟨m, -, hm⟩ := hnat (c x j) ⟨x, hx, rfl⟩
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      have h₁ := dimension_add_le_dimension_add (Γ := fun y t => y ∈ B j ∧ c y j = t) (A := B j)
        (B := (univ : Set M)) (e := 0) (e' := e)
        (.and ((hB j).comp .fst) (.eq_sort ((DefinableOver.apply j).comp (hc'.comp .fst)) .snd))
        (fun _ _ _ => mem_univ _) (fun y hy => ?_) fun t _ => ?_
      · have h₂ := h₁.trans (add_le_add (dimension_line_le isDefinableSetOver_univ) le_rfl)
        rw [Nat.cast_zero, add_zero] at h₂
        refine lt_of_le_of_lt h₂ ?_
        rw [hd]
        exact_mod_cast (by omega : 1 + e < e + 2)
      · rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) (c y j)]
        exact dimension_mono (singleton_subset_iff.2 ⟨hy, rfl⟩)
      · obtain hem | ht := {x | x ∈ B j ∧ c x j = t}.eq_empty_or_nonempty
        · rw [dimension_eq_bot_iff.2 hem]
          exact bot_le
        · obtain ⟨m, hm, hm'⟩ := hnat t ht
          rw [hm]
          exact_mod_cast (by omega : m ≤ e)
    have hbot : ⊥ < L.dimension M A := by
      rw [hd]
      exact WithBot.bot_lt_coe _
    obtain ⟨hU, hUd⟩ := dimension_biUnion_lt hB hbot Finset.univ fun j _ => hBd j
    have hA' : L.IsDefinableSetOver (univ : Set M) (A \ ⋃ j ∈ Finset.univ, B j) := hA.and hU.not
    refine .inr ⟨A \ ⋃ j ∈ Finset.univ, B j, sdiff_subset, hA', fun z => ?_, ?_⟩
    · have hF : L.IsDefinableSetOver (univ : Set M) {y | y ∈ A ∧ f y = z} :=
        .and hA (.eq_sort hf (.const_sort z))
      refine (finite_setOf_dimension_slice_eq hc hc' hF (hk z)).subset ?_
      rintro x ⟨⟨hxA, hx⟩, rfl⟩ j
      by_contra h₁
      exact hx (mem_iUnion₂.2 ⟨j, Finset.mem_univ j, hxA, h₁⟩)
    · have h₁ : A ⊆ (A \ ⋃ j ∈ Finset.univ, B j) ∪ ⋃ j ∈ Finset.univ, B j := by
        rw [sdiff_union_self]
        exact subset_union_left
      have h₂ := dimension_mono (L := L) (M := M) h₁
      rw [dimension_union hA'] at h₂
      exact (le_max_iff.1 h₂).resolve_right hUd.not_ge

/-- **Restriction to a set with finite fibres.** Let `A` be a definable set, and let `f` be a
definable map to an arbitrary sort such that all fibres of `f` on `A` have dimension at most `k`.
Then `A` has a definable subset `A'` such that all fibres of `f` on `A'` are finite and
`dim A ≤ dim A' + k`. -/
theorem exists_finite_fibers {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f) (k : ℕ)
    {A : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A)
    (hk : ∀ z, L.dimension M {y | y ∈ A ∧ f y = z} ≤ k) :
    ∃ A' ⊆ A, L.IsDefinableSetOver (univ : Set M) A' ∧ (∀ z, {y | y ∈ A' ∧ f y = z}.Finite) ∧
      L.dimension M A ≤ L.dimension M A' + k := by
  induction k generalizing A with
  | zero =>
    obtain ⟨A₁, -, -, ⟨y, hy⟩, -, h⟩ | ⟨A', h₁, h₂, h₃, h₄⟩ :=
      exists_slice_or_finite_fibers hf hA hk
    · refine absurd (h (f y)) (not_lt.2 ?_)
      rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) y]
      exact dimension_mono (singleton_subset_iff.2 ⟨hy, rfl⟩)
    · exact ⟨A', h₁, h₂, h₃, by simpa using h₄⟩
  | succ k ih =>
    obtain ⟨A₁, hA₁, hD, -, hd, h⟩ | ⟨A', h₁, h₂, h₃, h₄⟩ :=
      exists_slice_or_finite_fibers hf hA hk
    · have h' (z : Z) : L.dimension M {y | y ∈ A₁ ∧ f y = z} ≤ k := by
        obtain hem | hne := {y | y ∈ A₁ ∧ f y = z}.eq_empty_or_nonempty
        · rw [dimension_eq_bot_iff.2 hem]
          exact bot_le
        · obtain ⟨_, hdimY⟩ := exists_dimension_eq L M Y
          obtain ⟨m, -, hm⟩ := hdimY _ hne
          have h' := h z
          rw [hm] at h' ⊢
          have h'' : m < k + 1 := by exact_mod_cast h'
          exact_mod_cast Nat.lt_succ_iff.1 h''
      obtain ⟨A', h₁, h₂, h₃, h₄⟩ := ih hD h'
      refine ⟨A', h₁.trans hA₁, h₂, h₃, hd.trans ((add_le_add h₄ le_rfl).trans (le_of_eq ?_))⟩
      rw [Nat.cast_succ, add_assoc]
    · refine ⟨A', h₁, h₂, h₃, h₄.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩

end FirstOrder.Language
