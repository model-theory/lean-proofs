module

public import Formalized.P0057.Component
public import Formalized.P0057.LocallyConstant
public import Formalized.P0057.Semigroup

/-!
# P0057: external types over the same coset

Let `X` be a group that is definable over the small elementary substructure `M` of the monster model
`U` of an NIP theory. Let `p` be a type on `X` all of whose left translates are invariant over `M`,
let `N` be its stabilizer, and let `a` be a Morley sequence of `p` over `M`.

* `P0057.Realizes`: an element `g` of `X` realizes the restriction of an external type `q` to `M`.
  The coset `gN` depends only on `q` (`P0057.Realizes.inv_mul_mem_stab`), every coset occurs
  (`P0057.exists_externalType_realizes`), and the coset of a product is the product of the cosets
  (`P0057.Realizes.mk_product`).
* `P0057.largeType`: the external type `p₀` of the sets that have a witness.
* `P0057.exists_product_eq`: if two external types `q₁` and `q₂` belong to the same coset, then
  there is an external type `r` such that `r * (q₁ * p₀) = r * (q₂ * p₀)`.

For the last statement consider finitely many externally definable sets `A`, and for each of them
the set `T` of all `g ∈ X(M)` such that `g⁻¹A` belongs to `p₀`. By the local constancy
(`P0057.exists_locally_constant`) there is an `M`-definable set `W` that contains a coset and on
which all these sets are constant. Let `y k N` be this coset, where `kN` is the coset of `q₁` and
`q₂`. By compactness, for `h ∈ X(M)` close to `y` and almost all `v` for `q₁` and for `q₂`, the
coset `h v N` is contained in `W`. So `h⁻¹T` belongs to `q₁` if and only if it belongs to `q₂`. An
external type `r` that contains all sets of such elements `h` has the required property.
-/

@[expose] public section

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]
  {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]
  {p : Ultrafilter X} {a : ℕ → X}

/-! ### The projection to the cosets -/

section Realizes

theorem realizes_iff {g : X} {q : ExternalType X M} : Realizes g q ↔
    ∀ S : Set X, L.IsDefinableSetOver (M : Set U) S → (g ∈ S ↔ S ∩ points X M ∈ q.sets) :=
  forall_congr' fun _ => by rw [isDefinableSubset_iff_over]

theorem isExternallyDefinable_of_isDefinableSetOver {S : Set X}
    (hS : L.IsDefinableSetOver (M : Set U) S) : IsExternallyDefinable X M (S ∩ points X M) :=
  isExternallyDefinable_inter_points ((isDefinableSubset_univ_iff M).2 (hS.mono (subset_univ _)))

/-- The restriction of every external type to `M` is realized in `X`. -/
theorem exists_realizes (hs : L.SaturatedOver (M : Set U)) (q : ExternalType X M) :
    ∃ g : X, Realizes g q := by
  obtain ⟨g, hg⟩ := q.exists_realization hs (finZeroElim : Fin 0 → U)
  exact ⟨g, realizes_iff.2 fun S hS => hg (Prod.snd ⁻¹' S) (hS.preimage .snd)⟩

/-- Every element of `X` realizes the restriction of some external type to `M`. -/
theorem exists_externalType_realizes (g : X) : ∃ q : ExternalType X M, Realizes g q := by
  classical
  obtain ⟨q, hq⟩ := exists_externalType (M := M)
    (𝓢 := {A | ∃ S, L.IsDefinableSetOver (M : Set U) S ∧ g ∈ S ∧ A = S ∩ points X M})
    (by
      rintro _ ⟨S, hS, -, rfl⟩
      exact isExternallyDefinable_of_isDefinableSetOver hS)
    fun t ht => by
      obtain ⟨S₀, hS₀, hgS₀, h⟩ : ∃ S₀, L.IsDefinableSetOver (M : Set U) S₀ ∧ g ∈ S₀ ∧
          ∀ A ∈ t, S₀ ∩ points X M ⊆ A := by
        induction t using Finset.induction_on with
        | empty => exact ⟨univ, .univ, mem_univ g, by simp⟩
        | insert A t _ ih =>
          obtain ⟨S₁, hS₁, hgS₁, h₁⟩ := ih fun B hB => ht (Finset.mem_insert_of_mem hB)
          obtain ⟨S, hS, hgS, rfl⟩ := ht (Finset.mem_insert_self _ _)
          refine ⟨S ∩ S₁, hS.inter hS₁, ⟨hgS, hgS₁⟩, fun B hB => ?_⟩
          obtain rfl | hB := Finset.mem_insert.1 hB
          · exact inter_subset_inter_left _ inter_subset_left
          · exact (inter_subset_inter_left _ inter_subset_right).trans (h₁ B hB)
      obtain ⟨x, hx, hxM⟩ := exists_isPointOver_mem M hS₀ ⟨g, hgS₀⟩
      exact ⟨x, mem_points_iff.2 hxM, fun A hA => h A hA ⟨hx, mem_points_iff.2 hxM⟩⟩
  refine ⟨q, realizes_iff.2 fun S hS => ⟨fun h => hq ⟨S, hS, h, rfl⟩, fun h => ?_⟩⟩
  by_contra hcon
  refine ExternalType.notMem_of_disjoint (hq ⟨Sᶜ, hS.compl, hcon, rfl⟩) ?_ h
  ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
  tauto

/-- The coset of a realization depends only on the external type. -/
theorem Realizes.inv_mul_mem_stab (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p)
    {g h : X} {q : ExternalType X M} (hg : Realizes g q) (hh : Realizes h q) :
    g⁻¹ * h ∈ stab M p :=
  P0057.inv_mul_mem_stab hs hp fun S hS =>
    (realizes_iff.1 hg S hS).trans (realizes_iff.1 hh S hS).symm

/-- There are realizations of two external types whose product realizes the product of the types. -/
theorem exists_realizes_product (hs : L.SaturatedOver (M : Set U)) (q r : ExternalType X M) :
    ∃ g h : X, Realizes g q ∧ Realizes h r ∧ Realizes (g * h) (product hs q r) := by
  obtain ⟨h, hh⟩ := exists_realizes hs r
  obtain ⟨g, hg⟩ := q.exists_realization hs h
  refine ⟨g, h, realizes_iff.2 fun S hS => hg (Prod.snd ⁻¹' S) (hS.preimage .snd), hh,
    realizes_iff.2 fun S hS => ?_⟩
  have hA := isExternallyDefinable_of_isDefinableSetOver hS
  rw [show g * h ∈ S ↔ (h, g) ∈ {z : X × X | z.2 * z.1 ∈ S} from Iff.rfl,
    hg {z : X × X | z.2 * z.1 ∈ S}
      (hS.preimage (f := fun z : X × X => z.2 * z.1) (by fun_prop))]
  change _ ↔ IsExternallyDefinable X M (S ∩ points X M) ∧ largeSet r (S ∩ points X M) ∈ q.sets
  rw [and_iff_right hA]
  refine iff_of_eq (congrArg (· ∈ q.sets) ?_)
  ext x
  simp only [largeSet, mem_inter_iff, mem_ofPred_eq, and_comm (b := x ∈ points X M)]
  refine and_congr_right fun hx => ?_
  have hx' : L.DefinableOver (M : Set U) fun _ : X => x := (mem_points_iff.1 hx).const
  rw [show x * h ∈ S ↔ h ∈ {y : X | x * y ∈ S} from Iff.rfl,
    realizes_iff.1 hh {y : X | x * y ∈ S}
      (hS.preimage (f := fun y : X => x * y) (by fun_prop))]
  refine iff_of_eq (congrArg (· ∈ r.sets) ?_)
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, h.1, mul_mem_points hx h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩

/-- **The projection to the cosets is a homomorphism.** -/
theorem Realizes.mk_product [(stab M p).Normal] (hs : L.SaturatedOver (M : Set U))
    (hp : IsInvariantType M p) {q r : ExternalType X M} {g h k : X} (hg : Realizes g q)
    (hh : Realizes h r) (hk : Realizes k (product hs q r)) :
    (k : X ⧸ stab M p) = (g : X ⧸ stab M p) * (h : X ⧸ stab M p) := by
  obtain ⟨g', h', hg', hh', hgh'⟩ := exists_realizes_product hs q r
  rw [QuotientGroup.eq.2 (hg.inv_mul_mem_stab hs hp hg'),
    QuotientGroup.eq.2 (hh.inv_mul_mem_stab hs hp hh'),
    QuotientGroup.eq.2 (hk.inv_mul_mem_stab hs hp hgh'), QuotientGroup.mk_mul]

end Realizes

/-! ### The type of the sets with a witness -/

section LargeType

variable {T : L.Theory}

theorem hasWitness_or_diff (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hp : IsInvariantType M p)
    (ha : IsMorley M p a) {A : Set X} (hA : IsExternallyDefinable X M A) :
    HasWitness M a A ∨ HasWitness M a (points X M \ A) := by
  obtain ⟨S, hS, rfl⟩ := hA
  refine (hasWitness_or_compl hT hp ha hS).imp
    (fun h => h.mono fun y hy hyS => ⟨hyS, mem_points_iff.2 hy⟩)
    fun h => h.mono fun y hy hyS => ⟨mem_points_iff.2 hy, fun h' => hyS h'.1⟩

/-- The external type `p₀`, which consists of the externally definable sets that have a witness. -/
def largeType (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hs : L.SaturatedOver (M : Set U))
    (hp : IsInvariantType M p) (ha : IsMorley M p a) : ExternalType X M where
  sets := {A | IsExternallyDefinable X M A ∧ HasWitness M a A}
  isExternallyDefinable h := h.1
  empty_notMem h := by
    obtain ⟨y, -, hy, -⟩ := HasWitness.exists_mem_inter hs hp ha h.2 h.2 h.2
    exact hy
  inter_mem {A B} hA hB := by
    refine ⟨hA.1.inter hB.1, ?_⟩
    refine (hasWitness_or_diff hT hp ha (hA.1.inter hB.1)).resolve_right fun h => ?_
    obtain ⟨y, -, hyA, hyB, hy⟩ := HasWitness.exists_mem_inter hs hp ha hA.2 hB.2 h
    exact hy.2 ⟨hyA, hyB⟩
  mem_of_superset hA hAB hB := ⟨hB, hA.2.mono fun _ _ hy => hAB hy⟩
  mem_or_diff_mem hA := (hasWitness_or_diff hT hp ha hA).imp (fun h => ⟨hA, h⟩)
    fun h => ⟨hA.sdiff, h⟩

theorem mem_largeSet_largeType (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p) (ha : IsMorley M p a) {S : Set X}
    (hS : IsDefinableSubset L univ S) {g : X} (hg : g ∈ points X M) :
    g ∈ largeSet (largeType hT hs hp ha) (S ∩ points X M) ↔ HasWitness M a ((g * ·) ⁻¹' S) := by
  have hA := isExternallyDefinable_inter_points (M := M) hS
  constructor
  · exact fun h => h.2.2.mono fun y _ hy => hy.2.1
  · refine fun h => ⟨hg, hA.translate hg, h.mono fun y hy hyS => ?_⟩
    exact ⟨mem_points_iff.2 hy, hyS, mul_mem_points hg (mem_points_iff.2 hy)⟩

/-! ### The factor -/

/-- Let `W` be `M`-definable and contain the coset `cN = y₀ k N`. Then there are `M`-definable sets
`Y` and `V` that contain `y₀` and `k`, such that `W` contains the coset `y v N` for all `y ∈ Y` and
`v ∈ V`. -/
theorem exists_forall_containsCoset (hN : (stab M p).Normal) (hs : L.SaturatedOver (M : Set U))
    (hp : IsInvariantType M p) {W : Set X} (hW : L.IsDefinableSetOver (M : Set U) W) {c y₀ k : X}
    (hc : ContainsCoset M p c W) (hck : c⁻¹ * (y₀ * k) ∈ stab M p) :
    ∃ Y V : Set X, L.IsDefinableSetOver (M : Set U) Y ∧ L.IsDefinableSetOver (M : Set U) V ∧
      y₀ ∈ Y ∧ k ∈ V ∧ ∀ y ∈ Y, ∀ v ∈ V, ContainsCoset M p (y * v) W := by
  have hev : {q : X × X × X | q.1 * q.2.1 * q.2.2 ∈ W} ∈
      L.typeFilter (M : Set U) y₀ ×ˢ L.typeFilter (M : Set U) k ×ˢ cosetFilter M p 1 := by
    refine hs.mem_of_forall (hW.preimage (f := fun q : X × X × X => q.1 * q.2.1 * q.2.2)
      (by fun_prop)) fun q hq => ?_
    have hq₁ : L.SameTypePt (M : Set U) y₀ q.1 := .of_mem_typeFilter fun R hR hRd =>
      (hq _ (prod_mem_prod hR univ_mem) (hRd.prod .univ)).1
    have hq₂ : L.SameTypePt (M : Set U) k q.2.1 := .of_mem_typeFilter fun R hR hRd =>
      (hq _ (prod_mem_prod univ_mem (prod_mem_prod hR univ_mem)) (.prod .univ (hRd.prod .univ))).2.1
    have hq₃ : q.2.2 ∈ stab M p := by
      by_contra hcon
      obtain ⟨W', hW', h1W', hqW'⟩ := exists_definable_of_notMem_stab hs hp isPointOver_one
        (x := q.2.2) (by simpa using hcon)
      exact hqW' (hq _ (prod_mem_prod univ_mem (prod_mem_prod univ_mem
        (mem_cosetFilter_iff.2 ⟨W', hW', h1W', subset_rfl⟩)))
          (.prod .univ (.prod .univ hW'))).2.2
    have h₁ : c⁻¹ * (q.1 * q.2.1 * q.2.2) ∈ stab M p := by
      rw [← QuotientGroup.eq] at hck ⊢
      rw [hck]
      simp only [QuotientGroup.mk_mul]
      rw [(QuotientGroup.eq_one_iff _).2 hq₃, mul_one,
        QuotientGroup.eq.2 (inv_mul_mem_stab hs hp hq₁),
        QuotientGroup.eq.2 (inv_mul_mem_stab hs hp hq₂)]
    have h₂ := hc _ h₁
    rwa [mul_inv_cancel_left] at h₂
  obtain ⟨Y, hY, S, hS, hYS⟩ := mem_prod_iff.1 hev
  obtain ⟨V, hV, S', hS', hVS⟩ := mem_prod_iff.1 hS
  obtain ⟨Y', hY', hy₀, hYY'⟩ := mem_typeFilter_iff.1 hY
  obtain ⟨V', hV', hk, hVV'⟩ := mem_typeFilter_iff.1 hV
  obtain ⟨W', -, h1W', hW'S⟩ := mem_cosetFilter_iff.1 hS'
  exact ⟨Y', V', hY', hV', hy₀, hk, fun y hy v hv h hh =>
    hYS (a := (y, v, h)) ⟨hYY' hy, hVS ⟨hVV' hv, hW'S (by simpa using h1W' h hh)⟩⟩⟩

/-- For finitely many externally definable sets there is an `M`-definable set that contains a coset
and on which the sets of the large translates are constant. -/
theorem exists_forall_locally_constant (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p) (ha : IsMorley M p a)
    (t : Finset (Set X)) (ht : ∀ A ∈ t, IsExternallyDefinable X M A) :
    ∃ W : Set X, L.IsDefinableSetOver (M : Set U) W ∧ (∃ c, ContainsCoset M p c W) ∧ ∀ A ∈ t,
      (∀ g ∈ points X M, ContainsCoset M p g W → g ∈ largeSet (largeType hT hs hp ha) A) ∨
        ∀ g ∈ points X M, ContainsCoset M p g W → g ∉ largeSet (largeType hT hs hp ha) A := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨univ, .univ, ⟨1, fun _ _ => mem_univ _⟩, by simp⟩
  | insert A t _ ih =>
    obtain ⟨W, hW, hcW, h⟩ := ih fun B hB => ht B (Finset.mem_insert_of_mem hB)
    obtain ⟨S, hS, rfl⟩ := ht A (Finset.mem_insert_self A t)
    obtain ⟨W', hW'W, hW', hcW', h'⟩ := exists_locally_constant hT hs hp ha hS hW hcW
    refine ⟨W', hW', hcW', fun B hB => ?_⟩
    obtain rfl | hB := Finset.mem_insert.1 hB
    · refine h'.imp (fun h₁ g hg hgW => ?_) fun h₁ g hg hgW => ?_
      · exact (mem_largeSet_largeType hT hs hp ha hS hg).2 (h₁ g (mem_points_iff.1 hg) hgW)
      · rw [mem_largeSet_largeType hT hs hp ha hS hg]
        exact h₁ g (mem_points_iff.1 hg) hgW
    · exact (h B hB).imp (fun h₁ g hg hgW => h₁ g hg (hgW.mono hW'W))
        fun h₁ g hg hgW => h₁ g hg (hgW.mono hW'W)

/-- **External types over the same coset have a common multiple.** If `q₁` and `q₂` belong to the
same coset of `N`, then `r * (q₁ * p₀) = r * (q₂ * p₀)` for some external type `r`. -/
theorem exists_product_eq (hN : (stab M p).Normal) (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p) (ha : IsMorley M p a)
    {q₁ q₂ : ExternalType X M} {k₁ k₂ : X} (hk₁ : Realizes k₁ q₁) (hk₂ : Realizes k₂ q₂)
    (hk : k₁⁻¹ * k₂ ∈ stab M p) :
    ∃ r, product hs r (product hs q₁ (largeType hT hs hp ha)) =
      product hs r (product hs q₂ (largeType hT hs hp ha)) := by
  classical
  set p₀ := largeType hT hs hp ha with hp₀
  let D (A : Set X) : Set X :=
    {h | (h ∈ largeSet q₁ (largeSet p₀ A) ↔ h ∈ largeSet q₂ (largeSet p₀ A)) ∧ h ∈ points X M}
  have hD {A : Set X} (hA : IsExternallyDefinable X M A) : IsExternallyDefinable X M (D A) := by
    have hA' := isExternallyDefinable_largeSet hs p₀ hA
    obtain ⟨S₁, hS₁, h₁⟩ := isExternallyDefinable_largeSet hs q₁ hA'
    obtain ⟨S₂, hS₂, h₂⟩ := isExternallyDefinable_largeSet hs q₂ hA'
    rw [← mem_definableSubsets (M := M)] at hS₁ hS₂
    refine ⟨(S₁ ∩ S₂) ∪ (S₁ᶜ ∩ S₂ᶜ), BooleanSubalgebra.sup_mem (BooleanSubalgebra.inf_mem hS₁ hS₂)
      (BooleanSubalgebra.inf_mem (BooleanSubalgebra.compl_mem hS₁)
        (BooleanSubalgebra.compl_mem hS₂)), ?_⟩
    ext x
    simp only [D, ← h₁, ← h₂, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq]
    tauto
  -- an external type that contains all these sets
  obtain ⟨r, hr⟩ := exists_externalType (M := M)
    (𝓢 := {B | ∃ A, IsExternallyDefinable X M A ∧ B = D A})
    (by
      rintro _ ⟨A, hA, rfl⟩
      exact hD hA)
    fun t ht => by
      have ht' : ∀ B ∈ t, ∃ A, IsExternallyDefinable X M A ∧ B = D A := fun B hB => ht hB
      choose! A hA using ht'
      obtain ⟨W, hW, ⟨c, hc⟩, h⟩ := exists_forall_locally_constant hT hs hp ha (t.image A)
        fun B hB => by
          obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hB
          exact (hA B' hB').1
      obtain ⟨Y₁, V₁, hY₁, hV₁, hy₁, hkV₁, h₁⟩ := exists_forall_containsCoset hN hs hp hW hc
        (y₀ := c * k₁⁻¹) (k := k₁) (by simp)
      obtain ⟨Y₂, V₂, hY₂, hV₂, hy₂, hkV₂, h₂⟩ := exists_forall_containsCoset hN hs hp hW hc
        (y₀ := c * k₁⁻¹) (k := k₂) (by simpa [mul_assoc] using hk)
      obtain ⟨x, ⟨hxY₁, hxY₂⟩, hxM⟩ := exists_isPointOver_mem M (hY₁.inter hY₂) ⟨_, hy₁, hy₂⟩
      have hx := mem_points_iff.2 hxM
      refine ⟨x, hx, fun B hB => ?_⟩
      rw [(hA B hB).2]
      -- whether `x` belongs to the two sets is decided by the set `W`
      have key {q : ExternalType X M} {V : Set X} (hV : V ∩ points X M ∈ q.sets)
          (hVW : ∀ v ∈ V, ContainsCoset M p (x * v) W) : x ∈ largeSet q (largeSet p₀ (A B)) ↔
            ∀ g ∈ points X M, ContainsCoset M p g W → g ∈ largeSet p₀ (A B) := by
        have hd := isExternallyDefinable_largeSet hs p₀ (hA B hB).1
        constructor
        · intro hmem
          refine (h _ (Finset.mem_image_of_mem A hB)).resolve_right fun hcon => ?_
          refine ExternalType.notMem_of_disjoint hV ?_ hmem.2
          ext v
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hv => hcon _ (mul_mem_points hx hv.1.2) (hVW v hv.1.1) hv.2.2
        · refine fun hall => ⟨hx, q.mem_of_superset hV (fun v hv => ⟨hv.2, ?_⟩) (hd.translate hx)⟩
          exact hall _ (mul_mem_points hx hv.2) (hVW v hv.1)
      refine ⟨(key ((realizes_iff.1 hk₁ V₁ hV₁).1 hkV₁) fun v hv => h₁ x hxY₁ v hv).trans
        (key ((realizes_iff.1 hk₂ V₂ hV₂).1 hkV₂) fun v hv => h₂ x hxY₂ v hv).symm, hx⟩
  refine ⟨r, ExternalType.eq_of_subset fun A hA => ?_⟩
  obtain ⟨hAd, hA⟩ := hA
  refine ⟨hAd, ?_⟩
  rw [largeSet_product hs _ _ hAd] at hA ⊢
  refine r.mem_of_superset (r.inter_mem hA (hr ⟨A, hAd, rfl⟩)) (fun x hx => hx.2.1.1 hx.1)
    (isExternallyDefinable_largeSet hs _ (isExternallyDefinable_largeSet hs _ hAd))

end LargeType

end P0057
