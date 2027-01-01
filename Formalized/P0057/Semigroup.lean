module

public import Formalized.P0057.GenericType
public import Mathlib.Topology.Bases

/-!
# P0057: the semigroup of the external types

Let `X` be a group that is definable over the elementary substructure `M` of `U`, and let `U` be
saturated over `M`. This file treats the space of the external types on `X` over `M`, that is, of
the ultrafilters on the Boolean algebra of the externally definable subsets of `X(M)`.

* `P0057.ExternalType.exists_ultrafilter`, `P0057.exists_externalType`: an external type is the
  restriction of an ultrafilter, and every family of externally definable sets with the finite
  intersection property belongs to an external type.
* `P0057.largeSet q A`: the set of all `g ∈ X(M)` such that `g⁻¹A` belongs to `q`. It is externally
  definable (`P0057.isExternallyDefinable_largeSet`): if `A` is the trace of `S`, and `b` realizes
  `q` over the parameters of `S` and `M`, then it is the trace of `S b⁻¹`.
* `P0057.semigroup`: so the product of external types exists, and it is associative.
* `P0057.IsMinimalFlow.mul_mem`, `P0057.IsMinimalFlow.exists_mul_eq`: a minimal flow `F` is a left
  ideal, and for all `q, q' ∈ F` there is `s` with `s * q = q'`.
* `P0057.eq_of_mul_eq`: cancellation in the Ellis group. If `F` is a left ideal with the second
  property, `u ∈ F` is an idempotent, and `p₁, p₂ ∈ uF` satisfy `r * p₁ * z = r * p₂ * z` for some
  `r` and `z`, then `p₁ = p₂`.
-/

@[expose] public section

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace P0057

/-! ### Cancellation in the Ellis group -/

section Algebra

variable {S : Type*} [Semigroup S] {F : Set S} {e : S}

/-- An idempotent of `F` is a right identity of `F`. -/
theorem mul_idempotent (hF : ∀ q ∈ F, ∀ q' ∈ F, ∃ s, s * q = q') (he : e ∈ F) (hee : e * e = e)
    {q : S} (hq : q ∈ F) : q * e = q := by
  obtain ⟨s, rfl⟩ := hF e he q hq
  rw [mul_assoc, hee]

/-- The set `eF` is a group: every element has an inverse. -/
theorem exists_inverse (hF' : ∀ s, ∀ q ∈ F, s * q ∈ F) (hF : ∀ q ∈ F, ∀ q' ∈ F, ∃ s, s * q = q')
    (he : e ∈ F) (hee : e * e = e) {h : S} (hh : h ∈ F) (heh : e * h = h) :
    ∃ h', e * h' = h' ∧ h' * h = e ∧ h * h' = e := by
  have key {h : S} (hh : h ∈ F) (heh : e * h = h) : ∃ h' ∈ F, e * h' = h' ∧ h' * h = e := by
    obtain ⟨s, hs⟩ := hF h hh e he
    refine ⟨e * (s * e), hF' _ _ (hF' _ _ he), by rw [← mul_assoc, hee], ?_⟩
    rw [mul_assoc, mul_assoc, heh, hs, hee]
  obtain ⟨h', hh', heh', h₁⟩ := key hh heh
  obtain ⟨h'', -, -, h₂⟩ := key hh' heh'
  refine ⟨h', heh', h₁, ?_⟩
  calc h * h' = e * h * h' := by rw [heh]
    _ = h'' * (h' * h) * h' := by rw [← h₂, mul_assoc h'' h' h]
    _ = h'' * h' := by rw [h₁, mul_assoc, heh']
    _ = e := h₂

/-- **Cancellation.** Let `p₁` and `p₂` be elements of the group `eF`. If `r * p₁ * z = r * p₂ * z`
for some elements `r` and `z` of the semigroup, then `p₁ = p₂`. -/
theorem eq_of_mul_eq (hF' : ∀ s, ∀ q ∈ F, s * q ∈ F) (hF : ∀ q ∈ F, ∀ q' ∈ F, ∃ s, s * q = q')
    (he : e ∈ F) (hee : e * e = e) {p₁ p₂ r z : S} (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F)
    (hep₁ : e * p₁ = p₁) (hep₂ : e * p₂ = p₂) (h : r * p₁ * z = r * p₂ * z) : p₁ = p₂ := by
  obtain ⟨t, -, -, ht⟩ := exists_inverse hF' hF he hee (hF' e _ (hF' z e he))
    (by rw [← mul_assoc, hee])
  obtain ⟨t', -, ht', -⟩ := exists_inverse hF' hF he hee (hF' e _ (hF' r e he))
    (by rw [← mul_assoc, hee])
  have h₁ {q : S} (hq : q ∈ F) : r * q = r * q * z * (e * t) := by
    calc r * q = r * (q * e) := by rw [mul_idempotent hF he hee hq]
      _ = r * (q * (e * (z * e) * t)) := by rw [ht]
      _ = r * (q * e * z * (e * t)) := by simp only [mul_assoc]
      _ = r * q * z * (e * t) := by rw [mul_idempotent hF he hee hq]; simp only [mul_assoc]
  have h₂ {q : S} (hq : e * q = q) : q = t' * (e * (r * q)) := by
    calc q = e * q := hq.symm
      _ = t' * (e * (r * e)) * q := by rw [ht']
      _ = t' * (e * (r * (e * q))) := by simp only [mul_assoc]
      _ = t' * (e * (r * q)) := by rw [hq]
  rw [h₂ hep₁, h₂ hep₂, h₁ hp₁, h₁ hp₂, h]

end Algebra

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]
  {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]

/-! ### Externally definable sets -/

section ExternallyDefinable

variable {A B : Set X}

omit [Group X] hX in
theorem IsExternallyDefinable.subset (h : IsExternallyDefinable X M A) : A ⊆ points X M := by
  obtain ⟨S, -, rfl⟩ := h
  exact inter_subset_right

omit [Group X] hX in
theorem isExternallyDefinable_inter_points {S : Set X} (hS : IsDefinableSubset L univ S) :
    IsExternallyDefinable X M (S ∩ points X M) := ⟨S, hS, rfl⟩

theorem IsExternallyDefinable.inter (hA : IsExternallyDefinable X M A)
    (hB : IsExternallyDefinable X M B) : IsExternallyDefinable X M (A ∩ B) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨S', hS', rfl⟩ := hB
  exact ⟨S ∩ S', (definableSubsets L X M).inf_mem hS hS', by rw [inter_inter_distrib_right]⟩

theorem IsExternallyDefinable.sdiff (hA : IsExternallyDefinable X M A) :
    IsExternallyDefinable X M (points X M \ A) := by
  obtain ⟨S, hS, rfl⟩ := hA
  refine ⟨Sᶜ, (definableSubsets L X M).compl_mem hS, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
  tauto

/-- The translate `g⁻¹A` of an externally definable set. -/
theorem IsExternallyDefinable.translate (hA : IsExternallyDefinable X M A) {g : X}
    (hg : g ∈ points X M) : IsExternallyDefinable X M {h | h ∈ points X M ∧ g * h ∈ A} := by
  obtain ⟨S, hS, rfl⟩ := hA
  refine ⟨(g * ·) ⁻¹' S, isDefinableSubset_preimage_mul M g hS, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · exact fun h => ⟨h.2, h.1, (pointsSubgroup X M).mul_mem (mem_points_iff.1 hg)
      (mem_points_iff.1 h.2) |> mem_points_iff.2⟩
  · exact fun h => ⟨h.2.1, h.1⟩

end ExternallyDefinable

theorem mul_mem_points {g h : X} (hg : g ∈ points X M) (hh : h ∈ points X M) :
    g * h ∈ points X M :=
  mem_points_iff.2 ((pointsSubgroup X M).mul_mem (mem_points_iff.1 hg) (mem_points_iff.1 hh))

theorem one_mem_points : (1 : X) ∈ points X M := mem_points_iff.2 isPointOver_one

/-! ### External types and ultrafilters -/

namespace ExternalType

variable {p q : ExternalType X M} {A B : Set X}

omit [Group X] hX in
theorem ext (h : p.sets = q.sets) : p = q := by
  cases p
  cases q
  cases h
  rfl

omit [Group X] hX in
theorem notMem_of_disjoint (hA : A ∈ p.sets) (hAB : A ∩ B = ∅) : B ∉ p.sets :=
  fun hB => p.empty_notMem (hAB ▸ p.inter_mem hA hB)

omit [Group X] hX in
/-- It is enough to know one inclusion. -/
theorem eq_of_subset (h : p.sets ⊆ q.sets) : p = q := by
  refine ext (h.antisymm fun A hA => ?_)
  refine (p.mem_or_diff_mem (q.isExternallyDefinable hA)).resolve_right fun hA' => ?_
  exact notMem_of_disjoint (h hA') (by ext; simp) hA

omit [Group X] hX in
theorem diff_mem_iff (hA : IsExternallyDefinable X M A) : points X M \ A ∈ p.sets ↔ A ∉ p.sets :=
  ⟨fun h => notMem_of_disjoint h (by ext; simp), (p.mem_or_diff_mem hA).resolve_left⟩

omit [Group X] hX in
/-- Every external type is the restriction of an ultrafilter on `X`. -/
theorem exists_ultrafilter (p : ExternalType X M) :
    ∃ F : Ultrafilter X, ∀ A, IsExternallyDefinable X M A → (A ∈ F ↔ A ∈ p.sets) := by
  classical
  obtain ⟨F, hF⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty p.sets fun t ht => by
    obtain rfl | ⟨A₀, hA₀⟩ := t.eq_empty_or_nonempty
    · obtain ⟨A, hA⟩ : p.sets.Nonempty := by
        by_contra hemp
        obtain h | h := p.mem_or_diff_mem
          (isExternallyDefinable_inter_points (S := ∅) (by simp [IsDefinableSubset]))
        exacts [hemp ⟨_, h⟩, hemp ⟨_, h⟩]
      obtain ⟨x, -⟩ := ne_empty_iff_nonempty.1 fun h => p.empty_notMem (h ▸ hA)
      exact ⟨x, by simp⟩
    · have h₁ : ∀ s : Finset (Set X), ↑s ⊆ p.sets → A₀ ∩ ⋂₀ ↑s ∈ p.sets := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro; simpa using ht hA₀
        | insert A s _ ih =>
          intro hs
          rw [Finset.coe_insert, sInter_insert, inter_left_comm]
          exact p.inter_mem (hs (Finset.mem_insert_self _ _))
            (ih fun B hB => hs (Finset.mem_insert_of_mem hB))
      refine (ne_empty_iff_nonempty.1 fun h => p.empty_notMem (h ▸ h₁ t ht)).mono ?_
      exact inter_subset_right
  refine ⟨F, fun A hA => ⟨fun h => ?_, fun h => hF h⟩⟩
  refine (p.mem_or_diff_mem hA).resolve_right fun h' => ?_
  refine F.empty_notMem ?_
  have := Filter.inter_mem h (hF h')
  rwa [inter_sdiff_self] at this

end ExternalType

/-- The external type that is given by an ultrafilter that contains `X(M)`. -/
def ofUltrafilter (F : Ultrafilter X) (hF : points X M ∈ F) : ExternalType X M where
  sets := {A | IsExternallyDefinable X M A ∧ A ∈ F}
  isExternallyDefinable h := h.1
  empty_notMem h := F.empty_notMem h.2
  inter_mem h h' := ⟨h.1.inter h'.1, inter_mem h.2 h'.2⟩
  mem_of_superset h hAB hB := ⟨hB, mem_of_superset h.2 hAB⟩
  mem_or_diff_mem {A} hA := by
    by_cases h : A ∈ F
    · exact .inl ⟨hA, h⟩
    · exact .inr ⟨hA.sdiff, inter_mem hF (Ultrafilter.compl_mem_iff_notMem.2 h)⟩

/-- A family of subsets of `X(M)` such that any finitely many of them have a common element in
`X(M)` is contained in an external type. -/
theorem exists_externalType {𝓢 : Set (Set X)} (h𝓢 : ∀ A ∈ 𝓢, IsExternallyDefinable X M A)
    (h : ∀ t : Finset (Set X), ↑t ⊆ 𝓢 → ∃ x ∈ points X M, ∀ A ∈ t, x ∈ A) :
    ∃ p : ExternalType X M, 𝓢 ⊆ p.sets := by
  classical
  obtain ⟨F, hF⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (insert (points X M) 𝓢) fun t ht => by
      obtain ⟨x, hx, hxt⟩ := h (t.erase (points X M)) fun A hA =>
        (ht (Finset.mem_of_mem_erase hA)).resolve_left (Finset.ne_of_mem_erase hA)
      refine ⟨x, fun A hA => ?_⟩
      by_cases hAM : A = points X M
      · rwa [hAM]
      · exact hxt A (Finset.mem_erase.2 ⟨hAM, hA⟩)
  exact ⟨ofUltrafilter F (hF (mem_insert _ _)), fun A hA => ⟨h𝓢 A hA, hF (mem_insert_of_mem _ hA)⟩⟩

/-- **Realizations of external types.** For every point `y` there is `b ∈ X` such that an
`M`-definable relation `R` holds for `(y, b)` if and only if the set of all `x ∈ X(M)` such that it
holds for `(y, x)` belongs to the external type `q`. -/
theorem ExternalType.exists_realization (hs : L.SaturatedOver (M : Set U)) {Y : Type*}
    [PlotSpace L U Y] [TupleSpace L (M : Set U) Y] (q : ExternalType X M) (y : Y) :
    ∃ b : X, ∀ R : Set (Y × X), L.IsDefinableSetOver (M : Set U) R →
      ((y, b) ∈ R ↔ {x | (y, x) ∈ R} ∩ points X M ∈ q.sets) := by
  obtain ⟨F, hF⟩ := q.exists_ultrafilter
  obtain ⟨b, hb⟩ := P0057.exists_realization hs F y
  have hM : points X M ∈ F := by
    have h₁ : IsDefinableSubset L univ (univ : Set X) := (definableSubsets L X M).top_mem
    obtain ⟨A, hA⟩ : ∃ A, A ∈ q.sets := (q.mem_or_diff_mem
      (isExternallyDefinable_inter_points h₁)).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    exact Filter.mem_of_superset ((hF A (q.isExternallyDefinable hA)).2 hA)
      (q.isExternallyDefinable hA).subset
  refine ⟨b, fun R hR => ?_⟩
  rw [hb R hR, ← hF _ (isExternallyDefinable_inter_points (isDefinableSubset_fiber hR y))]
  exact ⟨fun h => Filter.inter_mem h hM, fun h => Filter.mem_of_superset h inter_subset_left⟩

/-! ### The product -/

/-- The set of all `g ∈ X(M)` such that the translate `g⁻¹A` belongs to the external type `q`. -/
def largeSet (q : ExternalType X M) (A : Set X) : Set X :=
  {g | g ∈ points X M ∧ {h | h ∈ points X M ∧ g * h ∈ A} ∈ q.sets}

theorem isExternallyDefinable_largeSet (hs : L.SaturatedOver (M : Set U)) (q : ExternalType X M)
    {A : Set X} (hA : IsExternallyDefinable X M A) :
    IsExternallyDefinable X M (largeSet q A) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨m, c, R, hR, rfl⟩ := exists_fiber M hS
  obtain ⟨b, hb⟩ := q.exists_realization hs c
  refine ⟨_, isDefinableSubset_fiber (Y := (Fin m → U) × X) (M := M)
    (R := {q | (q.1.1, q.2 * q.1.2) ∈ R}) (hR.preimage (by fun_prop)) (c, b), ?_⟩
  ext g
  simp only [largeSet, mem_inter_iff, mem_ofPred_eq, and_comm (b := g ∈ points X M)]
  refine and_congr_right fun hg => ?_
  have hg' : L.DefinableOver (M : Set U) fun _ : (Fin m → U) × X => g :=
    (mem_points_iff.1 hg).const
  rw [show (c, g * b) ∈ R ↔ (c, b) ∈ {q : (Fin m → U) × X | (q.1, g * q.2) ∈ R} from Iff.rfl,
    hb {q | (q.1, g * q.2) ∈ R} (hR.preimage (by fun_prop))]
  refine iff_of_eq (congrArg (· ∈ q.sets) ?_)
  ext h
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h' => ⟨h'.2, h'.1, mul_mem_points hg h'.2⟩, fun h' => ⟨h'.2.1, h'.1⟩⟩

theorem largeSet_sdiff (q : ExternalType X M) {A : Set X} (hA : IsExternallyDefinable X M A) :
    largeSet q (points X M \ A) = points X M \ largeSet q A := by
  ext g
  simp only [largeSet, mem_ofPred_eq, Set.mem_sdiff, not_and]
  refine and_congr_right fun hg => ?_
  rw [forall_prop_of_true hg, ← ExternalType.diff_mem_iff (hA.translate hg)]
  refine iff_of_eq (congrArg (· ∈ q.sets) ?_)
  ext h
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_and]
  exact and_congr_right fun hh => ⟨fun h' _ => h'.2, fun h' => ⟨mul_mem_points hg hh, h' hh⟩⟩

theorem largeSet_inter (q : ExternalType X M) {A B : Set X} (hA : IsExternallyDefinable X M A)
    (hB : IsExternallyDefinable X M B) : largeSet q (A ∩ B) = largeSet q A ∩ largeSet q B := by
  ext g
  simp only [largeSet, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨⟨hg, q.mem_of_superset h (fun x hx => ⟨hx.1, hx.2.1⟩) (hA.translate hg)⟩,
      hg, q.mem_of_superset h (fun x hx => ⟨hx.1, hx.2.2⟩) (hB.translate hg)⟩
  · rintro ⟨⟨hg, h⟩, -, h'⟩
    exact ⟨hg, q.mem_of_superset (q.inter_mem h h') (fun x hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩)
      ((hA.inter hB).translate hg)⟩

theorem largeSet_mono (q : ExternalType X M) {A B : Set X} (hB : IsExternallyDefinable X M B)
    (h : A ⊆ B) : largeSet q A ⊆ largeSet q B := fun _ hg =>
  ⟨hg.1, q.mem_of_superset hg.2 (fun _ hx => ⟨hx.1, h hx.2⟩) (hB.translate hg.1)⟩

/-- The product `p * q` of two external types. -/
def product (hs : L.SaturatedOver (M : Set U)) (p q : ExternalType X M) : ExternalType X M where
  sets := {A | IsExternallyDefinable X M A ∧ largeSet q A ∈ p.sets}
  isExternallyDefinable h := h.1
  empty_notMem h := by
    refine p.empty_notMem ((congrArg (· ∈ p.sets) ?_).mp h.2)
    ext g
    simp [largeSet, q.empty_notMem]
  inter_mem h h' := ⟨h.1.inter h'.1, by
    rw [largeSet_inter q h.1 h'.1]
    exact p.inter_mem h.2 h'.2⟩
  mem_of_superset h hAB hB := ⟨hB,
    p.mem_of_superset h.2 (largeSet_mono q hB hAB) (isExternallyDefinable_largeSet hs q hB)⟩
  mem_or_diff_mem {A} hA := by
    refine (p.mem_or_diff_mem (isExternallyDefinable_largeSet hs q hA)).imp (fun h => ⟨hA, h⟩)
      fun h => ⟨hA.sdiff, ?_⟩
    rwa [largeSet_sdiff q hA]

theorem isProduct_product (hs : L.SaturatedOver (M : Set U)) (p q : ExternalType X M) :
    IsProduct p q (product hs p q) := fun _ hA => ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

theorem IsProduct.eq_product (hs : L.SaturatedOver (M : Set U)) {p q r : ExternalType X M}
    (h : IsProduct p q r) : r = product hs p q :=
  ExternalType.eq_of_subset fun A hA =>
    ⟨r.isExternallyDefinable hA, (h A (r.isExternallyDefinable hA)).1 hA⟩

theorem largeSet_product (hs : L.SaturatedOver (M : Set U)) (p q : ExternalType X M) {A : Set X}
    (hA : IsExternallyDefinable X M A) :
    largeSet (product hs p q) A = largeSet p (largeSet q A) := by
  ext g
  refine and_congr_right fun hg => ?_
  change IsExternallyDefinable X M _ ∧ largeSet q _ ∈ p.sets ↔ _
  rw [and_iff_right (hA.translate hg)]
  refine iff_of_eq (congrArg (· ∈ p.sets) ?_)
  ext h
  simp only [largeSet, mem_ofPred_eq]
  refine and_congr_right fun hh => ?_
  rw [and_iff_right (mul_mem_points hg hh)]
  refine iff_of_eq (congrArg (· ∈ q.sets) ?_)
  ext k
  simp only [mem_ofPred_eq, mul_assoc]
  exact and_congr_right fun hk => and_iff_right (mul_mem_points hh hk)

/-- **The semigroup of the external types.** -/
@[reducible] def semigroup (hs : L.SaturatedOver (M : Set U)) : Semigroup (ExternalType X M) where
  mul := product hs
  mul_assoc p q r := by
    refine ExternalType.ext (Set.ext fun A => ?_)
    change IsExternallyDefinable X M A ∧ (IsExternallyDefinable X M (largeSet r A) ∧
      largeSet q (largeSet r A) ∈ p.sets) ↔
        IsExternallyDefinable X M A ∧ largeSet (product hs q r) A ∈ p.sets
    refine and_congr_right fun hA => ?_
    rw [and_iff_right (isExternallyDefinable_largeSet hs r hA), largeSet_product hs q r hA]

/-! ### Flows -/

/-- The external type of a point of `X(M)`. -/
def pointType (g : X) (hg : g ∈ points X M) : ExternalType X M := ofUltrafilter (pure g) hg

/-- The product with the type of a point is the translate. -/
theorem isTranslate_product (hs : L.SaturatedOver (M : Set U)) {g : X} (hg : g ∈ points X M)
    (q : ExternalType X M) : IsTranslate g q (product hs (pointType g hg) q) := fun _ hA =>
  ⟨fun h => h.2.2.2, fun h => ⟨hA, isExternallyDefinable_largeSet hs q hA, hg, h⟩⟩

omit [Group X] hX in
theorem isOpen_setOf_mem (A : Set X) : IsOpen {p : ExternalType X M | A ∈ p.sets} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨A, rfl⟩

theorem isTopologicalBasis : TopologicalSpace.IsTopologicalBasis
    (range fun A : Set X => {p : ExternalType X M | A ∈ p.sets}) where
  exists_subset_inter := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ p ⟨hA, hB⟩
    refine ⟨_, ⟨A ∩ B, rfl⟩, p.inter_mem hA hB, fun q hq => ⟨?_, ?_⟩⟩
    · exact q.mem_of_superset hq inter_subset_left (p.isExternallyDefinable hA)
    · exact q.mem_of_superset hq inter_subset_right (p.isExternallyDefinable hB)
  sUnion_eq := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨A, hA⟩ : ∃ A, A ∈ p.sets := (p.mem_or_diff_mem (isExternallyDefinable_inter_points
      (definableSubsets L X M).top_mem)).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    exact ⟨_, ⟨A, rfl⟩, hA⟩
  eq_generateFrom := rfl

/-- A point outside of a closed set is separated from it by a basic open set. -/
theorem exists_mem_forall_notMem {F : Set (ExternalType X M)} (hF : IsClosed F)
    {r : ExternalType X M} (hr : r ∉ F) : ∃ A ∈ r.sets, ∀ q ∈ F, A ∉ q.sets := by
  obtain ⟨_, ⟨A, rfl⟩, hA, hAF⟩ := isTopologicalBasis.exists_subset_of_mem_open
    (show r ∈ Fᶜ from hr) hF.isOpen_compl
  exact ⟨A, hA, fun q hq hAq => hAF hAq hq⟩

/-- A subflow is a left ideal of the semigroup. -/
theorem IsSubflow.product_mem (hs : L.SaturatedOver (M : Set U)) {F : Set (ExternalType X M)}
    (hF : IsSubflow F) (s : ExternalType X M) {q : ExternalType X M} (hq : q ∈ F) :
    product hs s q ∈ F := by
  by_contra hcon
  obtain ⟨A, hA, hAF⟩ := exists_mem_forall_notMem hF.2.1 hcon
  obtain ⟨g, hg, hgA⟩ := ne_empty_iff_nonempty.1 fun h => s.empty_notMem (h ▸ hA.2)
  have h₁ := isTranslate_product hs hg q
  exact hAF _ (hF.2.2 g hg q hq _ h₁) ((h₁ A hA.1).2 hgA)

/-- Every element of a minimal flow generates it as a left ideal. -/
theorem IsMinimalFlow.exists_product_eq (hs : L.SaturatedOver (M : Set U))
    {F : Set (ExternalType X M)} (hF : IsMinimalFlow F) {q q' : ExternalType X M} (hq : q ∈ F)
    (hq' : q' ∈ F) : ∃ s, product hs s q = q' := by
  classical
  -- the closure of the orbit of `q` is a subflow
  let K : Set (ExternalType X M) := F ∩ {r | ∀ A ∈ r.sets, (largeSet q A).Nonempty}
  have hK : IsSubflow K := by
    refine ⟨⟨q, hq, fun A hA => ⟨1, one_mem_points, ?_⟩⟩, hF.1.2.1.inter ?_, ?_⟩
    · refine (congrArg (· ∈ q.sets) ?_).mp hA
      ext h
      simpa using fun hh => (q.isExternallyDefinable hA).subset hh
    · rw [← isOpen_compl_iff]
      have h₁ : {r : ExternalType X M | ∀ A ∈ r.sets, (largeSet q A).Nonempty}ᶜ =
          ⋃ A : {A : Set X // ¬ (largeSet q A).Nonempty}, {r | A.1 ∈ r.sets} := by
        ext r
        simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, Subtype.exists]
        exact ⟨fun ⟨A, hA, h⟩ => ⟨A, h, hA⟩, fun ⟨A, h, hA⟩ => ⟨A, hA, h⟩⟩
      rw [h₁]
      exact isOpen_iUnion fun A => isOpen_setOf_mem A.1
    · rintro g hg r ⟨hr, hrK⟩ r' hr'
      refine ⟨hF.1.2.2 g hg r hr r' hr', fun A hA => ?_⟩
      have hAd := r'.isExternallyDefinable hA
      obtain ⟨g', hg', h⟩ := hrK _ ((hr' A hAd).1 hA)
      refine ⟨g * g', mul_mem_points hg hg',
        q.mem_of_superset h (fun x hx => ⟨hx.1, ?_⟩) (hAd.translate (mul_mem_points hg hg'))⟩
      rw [mul_assoc]
      exact hx.2.2
  have hq'K : q' ∈ K := hF.2 hK inter_subset_left hq'
  -- a type that contains all the sets `largeSet q A`
  obtain ⟨s, hsq⟩ := exists_externalType (M := M) (𝓢 := {B | ∃ A ∈ q'.sets, B = largeSet q A})
    (by
      rintro _ ⟨A, hA, rfl⟩
      exact isExternallyDefinable_largeSet hs q (q'.isExternallyDefinable hA))
    fun t ht => by
      obtain ⟨A₀, hA₀, hA₀t⟩ : ∃ A₀ ∈ q'.sets, ∀ B ∈ t, largeSet q A₀ ⊆ B := by
        induction t using Finset.induction_on with
        | empty =>
          obtain ⟨A, hA⟩ : ∃ A, A ∈ q'.sets := (q'.mem_or_diff_mem
            (isExternallyDefinable_inter_points (definableSubsets L X M).top_mem)).elim
              (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
          exact ⟨A, hA, by simp⟩
        | insert B t _ ih =>
          obtain ⟨A₁, hA₁, hA₁t⟩ := ih fun B' hB' => ht (Finset.mem_insert_of_mem hB')
          obtain ⟨A, hA, rfl⟩ := ht (Finset.mem_insert_self _ _)
          refine ⟨A ∩ A₁, q'.inter_mem hA hA₁, fun B' hB' => ?_⟩
          rw [largeSet_inter q (q'.isExternallyDefinable hA) (q'.isExternallyDefinable hA₁)]
          obtain rfl | hB' := Finset.mem_insert.1 hB'
          · exact inter_subset_left
          · exact inter_subset_right.trans (hA₁t B' hB')
      obtain ⟨g, hg⟩ := hq'K.2 A₀ hA₀
      exact ⟨g, hg.1, fun B hB => hA₀t B hB hg⟩
  exact ⟨s, (ExternalType.eq_of_subset (p := q') (q := product hs s q) fun A hA =>
    ⟨q'.isExternallyDefinable hA, hsq ⟨A, hA, rfl⟩⟩).symm⟩

end P0057
