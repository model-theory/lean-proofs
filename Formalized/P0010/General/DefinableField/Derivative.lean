module

public import Formalized.Common.Generic.GenericDeriv
public import Formalized.Common.Generic.Nhds

/-!
# The derivative of the multiplication in a definable field

Let `K` be a saturated o-minimal expansion of an ordered field, and let `F` be a field whose
elements are points of `K ^ d`, such that the set of these points has an interior point and the
operations of `F` are definable without parameters in `K` (`P0010.FieldPoints`). We show that there
is a homomorphism of rings from `F` to the ring of `d × d` matrices over `K`
(`P0010.FieldPoints.exists_ringHom`).

Let `a` be a generic element of `F`. The matrix that belongs to `t` is the derivative at `a` of the
map `z ↦ a + t (z - a)`, which has the fixed point `a`. This is the argument of M. Otero,
Y. Peterzil and A. Pillay, *On groups and rings definable in o-minimal expansions of real closed
fields*, Bull. London Math. Soc. 28 (1996), 7–14, Lemma 4.3. Definable maps are differentiable at
generic points. But the points at which we need derivatives, such as the point `(a, a)` for the map
`(z, w) ↦ z + w - a`, are not generic. So we write the maps as compositions of maps that are
differentiable at generic points, by means of an additional generic element. The derivative of the
map `(z, w) ↦ z + w - a` at `(a, a)` is the addition of vectors, and with the chain rule it follows
that sums and products of elements of `F` are mapped to sums and products of matrices.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v w

namespace P0010

variable (L : Language.{u, v}) (K : Type w) [Field K] [TopologicalSpace K] [L.Structure K]

/-- A field `F` whose elements are points of `K ^ d`, such that the set of these points is definable
and has an interior point, and such that the operations of `F` are given by definable functions.
*Definable* means definable without parameters. -/
structure FieldPoints (d : ℕ) (F : Type w) [Field F] where
  d_pos : 0 < d
  /-- The point that is given by an element of `F`. -/
  emb : F → Fin d → K
  injective : Function.Injective emb
  interior_nonempty : (interior (range emb)).Nonempty
  definable_range : L.IsDefinableSetOver (∅ : Set K) (range emb)
  /-- The addition, as a function of points. -/
  add : (Fin d → K) × (Fin d → K) → Fin d → K
  /-- The subtraction, as a function of points. -/
  sub : (Fin d → K) × (Fin d → K) → Fin d → K
  /-- The multiplication, as a function of points. -/
  mul : (Fin d → K) × (Fin d → K) → Fin d → K
  /-- The division, as a function of points. -/
  div : (Fin d → K) × (Fin d → K) → Fin d → K
  definable_add : L.DefinableOver (∅ : Set K) add
  definable_sub : L.DefinableOver (∅ : Set K) sub
  definable_mul : L.DefinableOver (∅ : Set K) mul
  definable_div : L.DefinableOver (∅ : Set K) div
  add_emb : ∀ x y, add (emb x, emb y) = emb (x + y)
  sub_emb : ∀ x y, sub (emb x, emb y) = emb (x - y)
  mul_emb : ∀ x y, mul (emb x, emb y) = emb (x * y)
  div_emb : ∀ x y, div (emb x, emb y) = emb (x / y)

/-- The first projection of a product is strictly differentiable. -/
theorem exists_hasSD_fst {K : Type w} [Field K] [TopologicalSpace K] [LinearOrder K]
    [IsStrictOrderedRing K] {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [CoordSpace K X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
    (q : X × Y) : ∃ A, HasSD (K := K) (fun q : X × Y => q.1) A q := by
  let A : Matrix (Idx K X) (Idx K (X × Y)) K :=
    Matrix.of fun i => Sum.elim ((1 : Matrix (Idx K X) (Idx K X) K) i) 0
  have h₁ : A.fstPart = (1 : Matrix (Idx K X) (Idx K X) K) := rfl
  have h₂ : A.sndPart = (0 : Matrix (Idx K X) (Idx K Y) K) := rfl
  refine ⟨A, fun ε hε => ⟨1, one_pos, fun x y _ _ r hr _ j => ?_⟩⟩
  have h₃ : A.mulVec (coord K (x - y)) = coord K (x.1 - y.1) := by
    have h₄ := mulVec_coord_prodMk A (x.1 - y.1) (x.2 - y.2)
    rw [h₁, h₂, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at h₄
    exact h₄
  rw [h₃, sub_self, Pi.zero_apply, abs_zero]
  exact mul_nonneg hε.le hr

/-- The second projection of a product is strictly differentiable. -/
theorem exists_hasSD_snd {K : Type w} [Field K] [TopologicalSpace K] [LinearOrder K]
    [IsStrictOrderedRing K] {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [CoordSpace K X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
    (q : X × Y) : ∃ A, HasSD (K := K) (fun q : X × Y => q.2) A q := by
  let A : Matrix (Idx K Y) (Idx K (X × Y)) K :=
    Matrix.of fun i => Sum.elim 0 ((1 : Matrix (Idx K Y) (Idx K Y) K) i)
  have h₁ : A.fstPart = (0 : Matrix (Idx K Y) (Idx K X) K) := rfl
  have h₂ : A.sndPart = (1 : Matrix (Idx K Y) (Idx K Y) K) := rfl
  refine ⟨A, fun ε hε => ⟨1, one_pos, fun x y _ _ r hr _ j => ?_⟩⟩
  have h₃ : A.mulVec (coord K (x - y)) = coord K (x.2 - y.2) := by
    have h₄ := mulVec_coord_prodMk A (x.1 - y.1) (x.2 - y.2)
    rw [h₁, h₂, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add] at h₄
    exact h₄
  rw [h₃, sub_self, Pi.zero_apply, abs_zero]
  exact mul_nonneg hε.le hr

namespace FieldPoints

variable {L K} [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {d : ℕ} {F : Type w} [Field F] (P : FieldPoints L K d F)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] [LinearOrder K] [TopologicalSpace K] [Field K] in
theorem mk_empty_lt (hK : IsBig L K κ) : #(∅ : Set K) < κ := by
  simpa using aleph0_pos.trans hK.aleph0_lt

omit [L.DefinableField K] in
/-- There are elements of the field that are generic over a given small set. -/
theorem exists_isGen (hK : IsBig L K κ) {D : Set K} (hD : #D < κ) : ∃ x, IsGen L D (P.emb x) := by
  obtain ⟨p, hp, hgen⟩ := hK.exists_isGen hD isOpen_interior P.interior_nonempty
  obtain ⟨x, rfl⟩ := interior_subset hp
  exact ⟨x, hgen⟩

omit [L.DefinableField K] in
/-- All points near a generic element are elements of the field. -/
theorem eventually_mem (hK : IsBig L K κ) {a : F} (ha : IsGen L (∅ : Set K) (P.emb a)) :
    ∀ᶠ p in 𝓝 (P.emb a), p ∈ range P.emb :=
  ha.eventually hK (mk_empty_lt hK) P.definable_range (mem_range_self a)

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The point `0` of the field is definable over every other point. -/
theorem crd_zero_subset (D : Set K) (x : F) :
    crd (P.emb 0) ⊆ L.dcl K (D ∪ crd (P.emb x)) := by
  have h := (P.definable_sub.mono (empty_subset D)).crd_subset (P.emb x, P.emb x)
  rwa [P.sub_emb, sub_self, crd_prodMk, union_self] at h

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- An element that is generic over another one is not zero. -/
theorem ne_zero_of_isGen {D : Set K} {x y : F} (hy : IsGen L (D ∪ crd (P.emb x)) (P.emb y)) :
    y ≠ 0 := by
  rintro rfl
  let i : Idx K (Fin d → K) := (⟨0, P.d_pos⟩ : Fin d)
  refine hy.2 _ (coord_mem_crd _ i) ((L.dcl K).monotone subset_union_left
    (P.crd_zero_subset D x (coord_mem_crd _ i)))

/-- A definable function is strictly differentiable at a generic point. -/
theorem exists_hasSD {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [CoordSpace K X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
    [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
    (hK : IsBig L K κ) {f : X → Y} (hf : L.DefinableOver (∅ : Set K) f) {q : X}
    (hq : IsGen L (∅ : Set K) q) : ∃ A, HasSD (K := K) f A q := by
  obtain ⟨Df, -, hDf⟩ := hq.exists_hasSD hK (mk_empty_lt hK) hf
  exact ⟨_, hDf.self_of_nhds.1⟩

/-- There is a function `H` with `H (z, w) = z + w - a` for the elements `z`, `w` of the field, and
its derivative at `(a, a)` is the addition of vectors. -/
theorem exists_hasSD_add (hK : IsBig L K κ) {a : F} (ha : IsGen L (∅ : Set K) (P.emb a)) :
    ∃ (H : (Fin d → K) × (Fin d → K) → Fin d → K)
      (W : Matrix (Idx K (Fin d → K)) (Idx K ((Fin d → K) × (Fin d → K))) K),
      HasSD (K := K) H W (P.emb a, P.emb a) ∧ (∀ x y, H (P.emb x, P.emb y) = P.emb (x + y - a)) ∧
        W.fstPart = 1 ∧ W.sndPart = 1 := by
  obtain ⟨c, hc⟩ := P.exists_isGen hK
    (hK.mk_union_lt (mk_empty_lt hK) (hK.mk_crd_lt (P.emb a)))
  have hac : IsGen L (∅ : Set K) (P.emb a, P.emb c) := isGen_prod_iff.2 ⟨ha, hc⟩
  have h₁ : IsGen L (∅ : Set K) (P.emb a, P.emb (c - a)) := by
    refine IsGen.of_map (f := fun q : (Fin d → K) × (Fin d → K) => (q.1, P.add (q.2, q.1))) ?_
      (.prodMk .fst (P.definable_add.comp (.prodMk .snd .fst))) rfl
    simpa only [P.add_emb, sub_add_cancel] using hac
  have h₂ : IsGen L (∅ : Set K) (P.emb (a - c), P.emb c) := by
    refine IsGen.of_map (f := fun q : (Fin d → K) × (Fin d → K) => (P.add q, q.2)) ?_
      (.prodMk P.definable_add .snd) rfl
    simpa only [P.add_emb, sub_add_cancel] using hac
  obtain ⟨A₁, hA₁⟩ := exists_hasSD hK P.definable_sub hac
  obtain ⟨A₂, hA₂⟩ := exists_hasSD hK P.definable_add h₁
  obtain ⟨A₃, hA₃⟩ := exists_hasSD hK P.definable_add h₂
  obtain ⟨B₁, hB₁⟩ := exists_hasSD_fst (K := K) (P.emb a, P.emb a)
  obtain ⟨B₂, hB₂⟩ := exists_hasSD_snd (K := K) (P.emb a, P.emb a)
  let H : (Fin d → K) × (Fin d → K) → Fin d → K := fun q =>
    P.add (P.sub (q.1, P.emb c), P.add (q.2, P.emb (c - a)))
  have hH (x y : F) : H (P.emb x, P.emb y) = P.emb (x + y - a) := by
    simp only [H, P.sub_emb, P.add_emb]
    exact congrArg P.emb (by ring)
  have hu := (HasSD.comp (f := fun q : (Fin d → K) × (Fin d → K) => q.1) hA₁.partial_fst hB₁)
  have hv := (HasSD.comp (f := fun q : (Fin d → K) × (Fin d → K) => q.2) hA₂.partial_fst hB₂)
  have huv := hu.prodMk hv
  have hval : (P.sub (P.emb a, P.emb c), P.add (P.emb a, P.emb (c - a))) =
      (P.emb (a - c), P.emb c) := by
    rw [P.sub_emb, P.add_emb, add_sub_cancel]
  have hA₃' : HasSD (K := K) P.add A₃
      (P.sub (P.emb a, P.emb c), P.add (P.emb a, P.emb (c - a))) := by
    rw [hval]
    exact hA₃
  obtain ⟨W, hHW⟩ : ∃ W, HasSD (K := K) H W (P.emb a, P.emb a) :=
    ⟨_, HasSD.comp (f := fun q : (Fin d → K) × (Fin d → K) =>
      (P.sub (q.1, P.emb c), P.add (q.2, P.emb (c - a)))) hA₃' huv⟩
  refine ⟨H, W, hHW, hH, ?_, ?_⟩
  · refine (hHW.partial_fst.congr ?_).unique (.id _)
    filter_upwards [P.eventually_mem hK ha] with p ⟨x, hx⟩
    rw [← hx, hH, add_sub_cancel_right]
  · refine (hHW.partial_snd.congr ?_).unique (.id _)
    filter_upwards [P.eventually_mem hK ha] with p ⟨x, hx⟩
    rw [← hx, hH, add_sub_cancel_left]

/-- The map `z ↦ a + t (z - a)`, as a function of points. -/
def scale (a t : F) (p : Fin d → K) : Fin d → K :=
  P.add (P.mul (P.emb t, p), P.emb ((1 - t) * a))

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] [Field K] in
theorem scale_emb (a t x : F) : P.scale a t (P.emb x) = P.emb (t * x + (1 - t) * a) := by
  rw [scale, P.mul_emb, P.add_emb]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] [Field K] in
theorem scale_self (a t : F) : P.scale a t (P.emb a) = P.emb a := by
  rw [scale_emb]
  exact congrArg P.emb (by ring)

/-- The map `z ↦ a + t (z - a)` is strictly differentiable at the generic element `a` if `t` is
generic over `a`. -/
theorem exists_hasSD_scale_of_isGen (hK : IsBig L K κ) {a : F}
    (ha : IsGen L (∅ : Set K) (P.emb a)) {t : F}
    (ht : IsGen L (∅ ∪ crd (P.emb a) : Set K) (P.emb t)) :
    ∃ A, HasSD (K := K) (P.scale a t) A (P.emb a) := by
  have hta : IsGen L (∅ : Set K) (P.emb t, P.emb a) :=
    isGen_prod_comm.1 (isGen_prod_iff.2 ⟨ha, ht⟩)
  have ha₀ : a ≠ 0 := P.ne_zero_of_isGen (isGen_prod_iff.1 hta).2
  have h₁ : IsGen L (∅ : Set K) (P.emb (t * a), P.emb ((1 - t) * a)) := by
    refine IsGen.of_map (f := fun q : (Fin d → K) × (Fin d → K) => (P.div (q.1, P.add q), P.add q))
      ?_ (.prodMk (P.definable_div.comp (.prodMk .fst P.definable_add)) P.definable_add) rfl
    have h₂ : t * a + (1 - t) * a = a := by ring
    simpa only [P.add_emb, P.div_emb, h₂, mul_div_cancel_right₀ t ha₀] using hta
  obtain ⟨A₁, hA₁⟩ := exists_hasSD hK P.definable_mul hta
  obtain ⟨A₂, hA₂⟩ := exists_hasSD hK P.definable_add h₁
  have h₂ : HasSD (K := K) (fun p => P.add (p, P.emb ((1 - t) * a))) A₂.fstPart
      (P.mul (P.emb t, P.emb a)) := by
    rw [P.mul_emb]
    exact hA₂.partial_fst
  exact ⟨_, HasSD.comp (f := fun p => P.mul (P.emb t, p)) h₂ hA₁.partial_snd⟩

/-- The map `z ↦ a + t (z - a)` is strictly differentiable at the generic element `a`. -/
theorem exists_hasSD_scale (hK : IsBig L K κ) {a : F} (ha : IsGen L (∅ : Set K) (P.emb a))
    (t : F) : ∃ A, HasSD (K := K) (P.scale a t) A (P.emb a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · -- a constant map
    refine ⟨0, (HasSD.const (P.emb a) (P.emb a)).congr ?_⟩
    filter_upwards [P.eventually_mem hK ha] with p ⟨x, hx⟩
    rw [← hx, scale_emb]
    exact congrArg P.emb (by ring)
  -- a product of two generic elements
  obtain ⟨s, hs⟩ := P.exists_isGen hK (hK.mk_union_lt
    (hK.mk_union_lt (mk_empty_lt hK) (hK.mk_crd_lt (P.emb a))) (hK.mk_crd_lt (P.emb t)))
  have hs₀ : s ≠ 0 := P.ne_zero_of_isGen hs
  have hr : IsGen L ((∅ ∪ crd (P.emb a)) ∪ crd (P.emb t) : Set K) (P.emb (t / s)) := by
    refine IsGen.of_map (f := fun q : Fin d → K => P.div (P.emb t, q)) ?_
      ((P.definable_div.mono (empty_subset _)).comp (.prodMk (.const_point
        (subset_union_right.trans ((L.dcl K).le_closure _))) .id)) rfl
    rwa [P.div_emb, div_div_cancel₀ ht]
  have hsub : (∅ ∪ crd (P.emb a) : Set K) ⊆ L.dcl K ((∅ ∪ crd (P.emb a)) ∪ crd (P.emb t)) :=
    subset_union_left.trans ((L.dcl K).le_closure _)
  obtain ⟨A₁, hA₁⟩ := P.exists_hasSD_scale_of_isGen hK ha (hs.mono hsub)
  obtain ⟨A₂, hA₂⟩ := P.exists_hasSD_scale_of_isGen hK ha (hr.mono hsub)
  have h₁ : HasSD (P.scale a s ∘ P.scale a (t / s)) (A₁ * A₂) (P.emb a) := by
    refine HasSD.comp ?_ hA₂
    rwa [scale_self]
  refine ⟨_, h₁.congr ?_⟩
  filter_upwards [P.eventually_mem hK ha] with p ⟨x, hx⟩
  rw [← hx, Function.comp_apply, scale_emb, scale_emb, scale_emb]
  refine congrArg P.emb ?_
  field_simp
  ring

/-- **The homomorphism to the ring of matrices.** Let `a` be a generic element of the field. There
is a homomorphism of rings that maps `t` to the derivative at `a` of the map `z ↦ a + t (z - a)`. -/
theorem exists_ringHom (hK : IsBig L K κ) {a : F} (ha : IsGen L (∅ : Set K) (P.emb a)) :
    ∃ Λ : F →+* Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K,
      ∀ t, HasSD (K := K) (P.scale a t) (Λ t) (P.emb a) := by
  choose Λ hΛ using P.exists_hasSD_scale hK ha
  have hmem := P.eventually_mem hK ha
  refine ⟨RingHom.mk' ⟨⟨Λ, ?_⟩, fun s t => ?_⟩ fun s t => ?_, hΛ⟩
  · refine ((hΛ 1).congr ?_).unique (.id _)
    filter_upwards [hmem] with p ⟨x, hx⟩
    rw [← hx, scale_emb]
    exact congrArg P.emb (by ring)
  · have h₁ : HasSD (P.scale a s ∘ P.scale a t) (Λ s * Λ t) (P.emb a) := by
      refine HasSD.comp ?_ (hΛ t)
      rw [scale_self]
      exact hΛ s
    refine (hΛ (s * t)).unique (h₁.congr ?_)
    filter_upwards [hmem] with p ⟨x, hx⟩
    rw [← hx, Function.comp_apply, scale_emb, scale_emb, scale_emb]
    exact congrArg P.emb (by ring)
  · obtain ⟨H, W, hHW, hH, hW₁, hW₂⟩ := P.exists_hasSD_add hK ha
    have h₁ : HasSD (H ∘ fun p => (P.scale a s p, P.scale a t p))
        (W * Matrix.fromRows (Λ s) (Λ t)) (P.emb a) := by
      refine HasSD.comp ?_ ((hΛ s).prodMk (hΛ t))
      rw [scale_self, scale_self]
      exact hHW
    have h₂ : W * Matrix.fromRows (Λ s) (Λ t) = Λ s + Λ t := by
      have h₃ : W = Matrix.fromCols W.fstPart W.sndPart := by
        ext i (j | j) <;> rfl
      rw [h₃, hW₁, hW₂, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.one_mul]
    refine (hΛ (s + t)).unique (h₂ ▸ h₁.congr ?_)
    filter_upwards [hmem] with p ⟨x, hx⟩
    rw [← hx, Function.comp_apply, scale_emb, scale_emb, hH, scale_emb]
    exact congrArg P.emb (by ring)

end FieldPoints

end P0010
