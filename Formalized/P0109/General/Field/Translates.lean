module

public import Formalized.P0109.General.Field.Boxes
public import Formalized.P0109.General.OMinimal.Dimension

/-!
# Translates of a set of full dimension

Let `M` be an o-minimal expansion of a dense linear order without endpoints, and let `G` be a
definable group. In arguments with a chart of `G`, a map from a box to `G`, one would like to
multiply an element of the image of the chart by other elements without leaving this image. In
general this is not possible, but there are many translates for which it works:

* `exists_dimension_translate_eq`: let `X` be a definable subset of `G` of full dimension, and let
  `u y` and `v y` be elements of `G` that depend on a point `y` of a definable set `A`. Then there
  is an element `g` of `G` such that `u y * g * v y` lies in `X` for all `y` in a subset of `A` of
  the same dimension as `A`.

This is a count of dimensions: for a fixed `y`, the set of all `g` such that `u y * g * v y` lies in
`X` has full dimension.

We also collect some facts on boxes in `M ^ n` and in `M ^ m × M ^ n`: a definable set of full
dimension contains a box (`exists_box_subset_of_dimension_eq`, `exists_box_prod_subset`), and a
definable map to `M ^ k` is continuous on a smaller box (`exists_box_continuousOn`,
`exists_box_prod_continuousOn`). For the group `G` we show that a definable map from a set of
dimension `dim G + e` to `G` has a fibre of dimension at least `e` (`exists_le_dimension_fiber`),
and that the centralizer of an arbitrary subset is definable
(`isDefinableSetOver_centralizer_set`).

These facts are used for the construction of a field (file `Coherent`) and for the coordinates of
the group (files `Chart`, `Splitting` and `Internal`).
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w w' w''

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

/-! ### Boxes -/

/-- A definable subset of `M ^ n` of dimension `n` contains a nonempty open box. -/
theorem exists_box_subset_of_dimension_eq {n : ℕ} {A : Set (Fin n → M)}
    (hA : L.IsDefinableSetOver (univ : Set M) A) (h : L.dimension M A = n) :
    ∃ a b : Fin n → M, (∀ i, a i < b i) ∧ box a b ⊆ A := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  rw [dimension_eq_dim_image (c := fun x => x) (fun _ _ h => h) .id hA, image_id',
    TauCeti.OMinimalStructure.dim_eq_iff_nonempty_interior] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, b, hab, hbox⟩ := exists_box_subset_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)
  exact ⟨a, b, fun i => (hab i).1.trans (hab i).2, hbox⟩

/-- A nonempty box that is contained in another box is a smaller box. -/
theorem isSubbox_of_subset {n : ℕ} {a b a' b' : Fin n → M} (h : ∀ i, a' i < b' i)
    (hsub : box a' b' ⊆ box a b) : IsSubbox a b a' b' := by
  choose x hx using fun i => exists_between (h i)
  have h₁ (i : Fin n) (t : M) (ht : t ∈ Ioo (a' i) (b' i)) : t ∈ Ioo (a i) (b i) := by
    have h₂ : Function.update x i t ∈ box a' b' := fun j => by
      obtain rfl | hj := eq_or_ne j i
      · simpa using ht
      · simpa [hj] using hx j
    simpa using hsub h₂ i
  refine ⟨h, fun i => le_of_not_gt fun hlt => ?_, fun i => le_of_not_gt fun hlt => ?_⟩
  · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hlt (h i))
    exact (h₁ i t ⟨ht, ht'.trans_le (min_le_right _ _)⟩).1.not_ge (ht'.le.trans (min_le_left _ _))
  · obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hlt (h i))
    exact (h₁ i t ⟨(le_max_right _ _).trans_lt ht, ht'⟩).2.not_ge ((le_max_left _ _).trans ht.le)

/-- If a subset of a definable set has a smaller dimension, then the complement has the dimension of
the set. -/
theorem dimension_sdiff_eq {Y : Type w'} [PlotSpace L M Y] [IsSort L M Y] [HasCoordinates L M Y]
    {A B : Set Y} (hB : L.IsDefinableSetOver (univ : Set M) B)
    (h : L.dimension M B < L.dimension M A) : L.dimension M (A \ B) = L.dimension M A := by
  refine (dimension_mono sdiff_subset).antisymm ?_
  have h₁ := dimension_mono (L := L) (M := M) (subset_sdiff_union A B)
  rw [union_comm, dimension_union hB] at h₁
  exact (le_max_iff.1 h₁).resolve_left h.not_ge

/-- A definable map is continuous on a smaller box. -/
theorem exists_box_continuousOn [τ : TopologicalSpace M] [OrderTopology M] {n k : ℕ}
    {f : (Fin n → M) → Fin k → M} (hf : L.DefinableOver (univ : Set M) f) {a b : Fin n → M}
    (hab : ∀ i, a i < b i) : ∃ a' b', IsSubbox a b a' b' ∧ ContinuousOn f (box a' b') := by
  have hB : L.IsDefinableSetOver (univ : Set M) (box a b) := isDefinableSetOver_box
  have hdim : L.dimension M (box a b) = n := dimension_box hab
  obtain rfl : τ = Preorder.topology M := OrderTopology.topology_eq_generate_intervals
  let := Preorder.topology M
  obtain ⟨B, hBA, hBD, hBd, hBc⟩ :=
    (hf.definableMapOn_oMinimalStructure hB).exists_dim_lt_continuousWithinAt (nonempty_box hab)
  have hBD' := definable_oMinimalStructure_iff_definableOver.1 hBD
  have hd (A : Set (Fin n → M)) (hA : L.IsDefinableSetOver (univ : Set M) A) :
      L.dimension M A = (L.oMinimalStructure M).dim A := by
    rw [dimension_eq_dim_image (c := fun x => x) (fun _ _ h => h) .id hA, image_id']
  have hBd' : L.dimension M B < L.dimension M (box a b) := by
    rw [hd _ hBD', hd _ hB]
    exact hBd
  have hD : L.IsDefinableSetOver (univ : Set M) (box a b \ B) := hB.and hBD'.not
  obtain ⟨a', b', hab', hsub⟩ := exists_box_subset_of_dimension_eq hD
    ((dimension_sdiff_eq hBD' hBd').trans hdim)
  exact ⟨a', b', isSubbox_of_subset hab' fun x hx => (hsub hx).1, fun x hx =>
    (hBc x (hsub hx)).mono fun y hy => (hsub hy).1⟩

/-! ### Products of two boxes -/

section Prod

variable {m n : ℕ}

/-- The two parts of a tuple. -/
def halves (w : Fin (m + n) → M) : (Fin m → M) × (Fin n → M) :=
  (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i))

theorem definableOver_halves :
    L.DefinableOver (univ : Set M) (halves : (Fin (m + n) → M) → (Fin m → M) × (Fin n → M)) := by
  unfold halves
  fun_prop

theorem halves_append (x : Fin m → M) (y : Fin n → M) : halves (Fin.append x y) = (x, y) :=
  Prod.ext (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_right _ _ i)

theorem injective_halves :
    Function.Injective (halves : (Fin (m + n) → M) → (Fin m → M) × (Fin n → M)) := by
  intro w w' h
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun (congrArg Prod.fst h) i
  | right i => exact congrFun (congrArg Prod.snd h) i

/-- A box in `M ^ (m + n)` is a product of two boxes. -/
theorem halves_mem_iff {a b w : Fin (m + n) → M} :
    halves w ∈ box (halves a).1 (halves b).1 ×ˢ box (halves a).2 (halves b).2 ↔ w ∈ box a b := by
  refine ⟨fun h i => ?_, fun h => ⟨fun i => h _, fun i => h _⟩⟩
  induction i using Fin.addCases with
  | left i => exact h.1 i
  | right i => exact h.2 i

theorem append_lt_append {a₁ b₁ : Fin m → M} {a₂ b₂ : Fin n → M} (h₁ : ∀ i, a₁ i < b₁ i)
    (h₂ : ∀ i, a₂ i < b₂ i) (i : Fin (m + n)) : Fin.append a₁ a₂ i < Fin.append b₁ b₂ i := by
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact h₁ i
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact h₂ i

theorem dimension_preimage_halves {A : Set ((Fin m → M) × (Fin n → M))}
    (hA : L.IsDefinableSetOver (univ : Set M) A) :
    L.dimension M (halves ⁻¹' A : Set (Fin (m + n) → M)) = L.dimension M A := by
  have hA' : L.IsDefinableSetOver (univ : Set M) (halves ⁻¹' A : Set (Fin (m + n) → M)) :=
    hA.comp definableOver_halves
  rw [← dimension_image_of_injOn definableOver_halves hA' injective_halves.injOn]
  exact congrArg _ (image_preimage_eq _ fun p => ⟨Fin.append p.1 p.2, halves_append _ _⟩)

/-- The dimension of a product of two boxes. -/
theorem dimension_box_prod {a₁ b₁ : Fin m → M} {a₂ b₂ : Fin n → M} (h₁ : ∀ i, a₁ i < b₁ i)
    (h₂ : ∀ i, a₂ i < b₂ i) : L.dimension M (box a₁ b₁ ×ˢ box a₂ b₂) = (m + n : ℕ) := by
  rw [← dimension_preimage_halves (isDefinableSetOver_box.prod isDefinableSetOver_box)]
  refine Eq.trans (congrArg _ (Set.ext fun w => ?_)) (dimension_box (L := L)
    (append_lt_append h₁ h₂))
  have h := halves_mem_iff (a := Fin.append a₁ a₂) (b := Fin.append b₁ b₂) (w := w)
  rwa [halves_append, halves_append] at h

/-- A definable subset of `M ^ m × M ^ n` of dimension `m + n` contains a product of two boxes. -/
theorem exists_box_prod_subset {A : Set ((Fin m → M) × (Fin n → M))}
    (hA : L.IsDefinableSetOver (univ : Set M) A) (h : L.dimension M A = (m + n : ℕ)) :
    ∃ (a₁ b₁ : Fin m → M) (a₂ b₂ : Fin n → M), (∀ i, a₁ i < b₁ i) ∧ (∀ i, a₂ i < b₂ i) ∧
      box a₁ b₁ ×ˢ box a₂ b₂ ⊆ A := by
  have hA' : L.IsDefinableSetOver (univ : Set M) (halves ⁻¹' A : Set (Fin (m + n) → M)) :=
    hA.comp definableOver_halves
  obtain ⟨a, b, hab, hsub⟩ := exists_box_subset_of_dimension_eq hA'
    ((dimension_preimage_halves hA).trans h)
  refine ⟨(halves a).1, (halves b).1, (halves a).2, (halves b).2, fun i => hab _, fun i => hab _,
    fun p hp => ?_⟩
  rw [← Prod.mk.eta (p := p), ← halves_append] at hp ⊢
  exact hsub (halves_mem_iff.1 hp)

/-- A definable map is continuous on a product of smaller boxes. -/
theorem exists_box_prod_continuousOn [TopologicalSpace M] [OrderTopology M] {k : ℕ}
    {f : (Fin m → M) × (Fin n → M) → Fin k → M} (hf : L.DefinableOver (univ : Set M) f)
    {a₁ b₁ : Fin m → M} {a₂ b₂ : Fin n → M} (h₁ : ∀ i, a₁ i < b₁ i) (h₂ : ∀ i, a₂ i < b₂ i) :
    ∃ a₁' b₁' a₂' b₂', IsSubbox a₁ b₁ a₁' b₁' ∧ IsSubbox a₂ b₂ a₂' b₂' ∧
      ContinuousOn f (box a₁' b₁' ×ˢ box a₂' b₂') := by
  obtain ⟨a, b, hsub, hcont⟩ := exists_box_continuousOn (hf.comp definableOver_halves)
    (append_lt_append h₁ h₂)
  refine ⟨(halves a).1, (halves b).1, (halves a).2, (halves b).2, ⟨fun i => hsub.lt _, fun i => ?_,
    fun i => ?_⟩, ⟨fun i => hsub.lt _, fun i => ?_, fun i => ?_⟩, ?_⟩
  · simpa [halves] using hsub.left (Fin.castAdd n i)
  · simpa [halves] using hsub.right (Fin.castAdd n i)
  · simpa [halves] using hsub.left (Fin.natAdd m i)
  · simpa [halves] using hsub.right (Fin.natAdd m i)
  · have h := hcont.comp (Fin.continuous_append m n).continuousOn
      (s := box (halves a).1 (halves b).1 ×ˢ box (halves a).2 (halves b).2) fun p hp => by
        rw [← halves_mem_iff, halves_append]
        exact hp
    refine h.congr fun p _ => ?_
    simp only [Function.comp_apply, halves_append]

end Prod

/-! ### Inverse maps and translates -/

section Sorts

variable {Y : Type w'} [PlotSpace L M Y] [IsSort L M Y]

/-- A definable map that is injective on a definable set has a definable inverse on the image. -/
theorem exists_leftInverse_of_injOn [Nonempty Y] {Z : Type w''} [PlotSpace L M Z] [IsSort L M Z]
    {c : Y → Z} (hc : L.DefinableOver (univ : Set M) c) {B : Set Y}
    (hB : L.IsDefinableSetOver (univ : Set M) B) (hinj : InjOn c B) :
    ∃ κ : Z → Y, L.DefinableOver (univ : Set M) κ ∧ ∀ y ∈ B, κ (c y) = y := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  have h : ∀ z, ∃ y, (y ∈ B ∧ c y = z) ∨ ((¬ ∃ y', y' ∈ B ∧ c y' = z) ∧ y = y₀) := fun z => by
    by_cases hz : ∃ y', y' ∈ B ∧ c y' = z
    · obtain ⟨y, hy⟩ := hz
      exact ⟨y, .inl hy⟩
    · exact ⟨y₀, .inr ⟨hz, rfl⟩⟩
  choose κ hκ using h
  have h₁ (y : Y) (hy : y ∈ B) : κ (c y) = y := by
    obtain h | h := hκ (c y)
    · exact hinj h.1 hy h.2
    · exact (h.1 ⟨y, hy, rfl⟩).elim
  refine ⟨κ, .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : Z × Y => (p.2 ∈ B ∧ c p.2 = p.1) ∨
      ((¬ ∃ y', y' ∈ B ∧ c y' = p.1) ∧ p.2 = y₀))), h₁⟩
  · constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [← h', h₁ _ h]
      · obtain h'' | h'' := hκ p.1
        · exact (h ⟨_, h''⟩).elim
        · exact h''.2.trans h'.symm
    · rintro h
      rw [← h]
      exact hκ p.1
  · refine .or (.and (hB.comp .snd) (.eq_sort (hc.comp .snd) .fst))
      (.and (.not (.exists_sort ?_)) (.eq_sort .snd (.const_sort y₀)))
    exact .and (hB.comp .snd) (.eq_sort (hc.comp .snd) (by fun_prop))

variable [HasCoordinates L M Y] {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G]
  [HasCoordinates L M G] [DefinableMul L M G]

/-- **Translates of a set of full dimension.** Let `X` be a definable subset of the definable group
`G` of full dimension, and let `u` and `v` be definable maps from a definable set `A` to `G`. Then
there is an element `g` of `G` such that the set of all `y` in `A` with `u y * g * v y ∈ X` has the
same dimension as `A`. -/
theorem exists_dimension_translate_eq {X : Set G} (hX : L.IsDefinableSetOver (univ : Set M) X)
    (hXd : L.dimension M X = L.dimension M (univ : Set G)) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) {u v : Y → G}
    (hu : L.DefinableOver (univ : Set M) u) (hv : L.DefinableOver (univ : Set M) v) :
    ∃ g : G, L.dimension M {y | y ∈ A ∧ u y * g * v y ∈ X} = L.dimension M A := by
  obtain rfl | ⟨y₀, hy₀⟩ := A.eq_empty_or_nonempty
  · exact ⟨1, by simp⟩
  by_contra! h
  have hlt (g : G) : L.dimension M {y | y ∈ A ∧ u y * g * v y ∈ X} < L.dimension M A :=
    lt_of_le_of_ne (dimension_mono fun y hy => hy.1) (h g)
  obtain ⟨_, hdimY⟩ := exists_dimension_eq L M Y
  obtain ⟨e, -, he⟩ := hdimY A ⟨y₀, hy₀⟩
  obtain ⟨_, hdimG⟩ := exists_dimension_eq L M G
  obtain ⟨d, -, hd⟩ := hdimG univ univ_nonempty
  -- For a fixed `y`, the set of all `g` is a translate of `X`.
  have hfib (y : Y) : L.dimension M {g | u y * g * v y ∈ X} = d := by
    have h₁ : (fun g => u y * g * v y) '' {g | u y * g * v y ∈ X} = X :=
      image_preimage_eq X fun x => ⟨(u y)⁻¹ * x * (v y)⁻¹, by simp [mul_assoc]⟩
    have h₂ : L.DefinableOver (univ : Set M) fun g : G => u y * g * v y := by fun_prop
    have h₃ : L.IsDefinableSetOver (univ : Set M) {g | u y * g * v y ∈ X} := hX.comp h₂
    rw [← hd, ← hXd, ← dimension_image_of_injOn h₂ h₃ fun g _ g' _ h => by simpa using h, h₁]
  have he₀ : e ≠ 0 := by
    rintro rfl
    have h₁ : {g | u y₀ * g * v y₀ ∈ X}.Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := M), hfib]
      exact WithBot.coe_ne_bot
    obtain ⟨g, hg⟩ := h₁
    refine (hlt g).not_ge ?_
    rw [he]
    exact dimension_nonneg ⟨y₀, hy₀, hg⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₀
  have h₁ := dimension_add_le_dimension_add (L := L) (M := M)
    (Γ := fun (y : Y) (g : G) => y ∈ A ∧ u y * g * v y ∈ X) (A := A) (B := univ) (e := d) (e' := e)
    (.and (hA.comp .fst) (hX.comp (g := fun p : Y × G => u p.1 * p.2 * v p.1)
      (.mul_group (.mul_group (hu.comp .fst) .snd) (hv.comp .fst))))
    (fun _ _ _ => mem_univ _) (fun y hy => ?_) fun g _ => ?_
  · rw [he, hd] at h₁
    have h₂ : e.succ + d ≤ d + e := by exact_mod_cast h₁
    omega
  · rw [← hfib y]
    exact dimension_mono fun g hg => ⟨hy, hg⟩
  · have h₂ := hlt g
    rw [he] at h₂
    obtain hem | hne := {y | y ∈ A ∧ u y * g * v y ∈ X}.eq_empty_or_nonempty
    · rw [dimension_eq_bot_iff.2 hem]
      exact bot_le
    · obtain ⟨k, -, hk⟩ := hdimY _ hne
      rw [hk] at h₂ ⊢
      have h₃ : k < e.succ := by exact_mod_cast h₂
      exact_mod_cast Nat.le_of_lt_succ h₃

/-- If a definable set has dimension at least `k + e` and its image under a definable map has
dimension at most `k`, then some fibre of the map has dimension at least `e`. -/
theorem exists_le_dimension_fiber {f : Y → G} (hf : L.DefinableOver (univ : Set M) f) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) {k e : ℕ} (h : L.dimension M A = (k + e : ℕ))
    (h' : L.dimension M (univ : Set G) = k) :
    ∃ g, (e : WithBot ℕ∞) ≤ L.dimension M {y | y ∈ A ∧ f y = g} := by
  have hne : A.Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := M), h]
    exact WithBot.coe_ne_bot
  cases e with
  | zero =>
    obtain ⟨y, hy⟩ := hne
    have h₁ : {y' | y' ∈ A ∧ f y' = f y}.Nonempty := ⟨y, hy, rfl⟩
    exact ⟨f y, by exact_mod_cast dimension_nonneg h₁⟩
  | succ e =>
    by_contra! hlt
    obtain ⟨_, hdim⟩ := exists_dimension_eq L M Y
    have h₁ := dimension_le_dimension_image_add hf hA (e := e) fun g => by
      obtain hem | hne := {y | y ∈ A ∧ f y = g}.eq_empty_or_nonempty
      · rw [dimension_eq_bot_iff.2 hem]
        exact bot_le
      · obtain ⟨j, -, hj⟩ := hdim _ hne
        have h₂ := hlt g
        rw [hj] at h₂ ⊢
        have h₃ : j < e + 1 := by exact_mod_cast h₂
        exact_mod_cast Nat.le_of_lt_succ h₃
    have h₂ := h₁.trans (add_le_add (dimension_mono (subset_univ _)) le_rfl)
    rw [h, h'] at h₂
    have h₃ : k + (e + 1) ≤ k + e := by exact_mod_cast h₂
    omega

variable (L M G) in
/-- A definable group is tame. -/
theorem isTameSort_self : IsTameSort L M G :=
  ⟨G, ‹_›, ‹_›, MonoidHom.id G, ‹_›, ‹_›, ‹_›, Function.surjective_id, .id, fun x hx _ => by
    simpa using hx⟩

/-- In a definable group the centralizer of an arbitrary set is definable. -/
theorem isDefinableSetOver_centralizer_set (A : Set G) :
    L.IsDefinableSetOver (univ : Set M) (Subgroup.centralizer A : Set G) := by
  obtain ⟨F, -, hF⟩ := (isTameSort_self L M G).exists_finset_centralizer_eq A
  rw [← hF]
  exact isDefinableSetOver_centralizer F

end Sorts

end P0109.General
