module

public import Formalized.Common.GenericJets.Boundary
public import Formalized.Common.GenericJets.Generators
public import Formalized.Common.GenericJets.RealClosed
public import Mathlib.Data.Finsupp.Encodable

/-!
# Extension of compatible embeddings

Let `φ` and `ψ` be compatible embeddings of a countable field `k` in `ℝ*` with closed images `A` and
`B`, let `x ∉ A`, and let `y ∉ B` be an element with the same cut in `k`. We show that there is an
isomorphism `τ` of the least closed set that contains `A` and `x` onto the least closed set that
contains `B` and `y`, which is compatible with the order and the functions, extends `ψ ∘ φ⁻¹` and
maps `x` to `y` (`exists_extension`).

1. Take one variable for every point of the hull of `A ∪ {x}` outside of `A`, and the countably many
   conditions that every polynomial over `k` in `x` and the coordinates of these points has the same
   sign at the values that we look for. Finitely many conditions are about the points of one good
   set, and they can be satisfied by `exists_sol_of_cut`. By saturation they can be satisfied at the
   same time. The homomorphism extends to the real closure (`exists_ringHom_hull`).
2. This `τ` is surjective. Indeed, there is also such a homomorphism `τ'` in the other direction,
   and `τ ∘ τ'` is an endomorphism of the hull of `B ∪ {y}` that fixes `B` and `y`. It permutes the
   solutions of every system over `y`, because they form a countable internal set, which is finite
   (`range_eq_hull_of_fix`).
-/

@[expose] public section

open Set

noncomputable section

namespace GenericJets

variable {J : Type} {D : JetData J}

variable {k : Type} [Field k] {φ ψ : k →+* ℝ*}

variable (D) in
/-- The least closed set that contains the image of `φ` and the element `x`, as a subfield. -/
def hullField (φ : k →+* ℝ*) (x : ℝ*) : Subfield ℝ* :=
  closedField (D := D) (isJetClosed_hull (acl_isPregeometry ℝ*) (range φ ∪ {x}))

variable (D φ) in
theorem coe_hullField (x : ℝ*) : (hullField D φ x : Set ℝ*) = D.hull (range φ ∪ {x}) := rfl

variable (D φ) in
theorem mem_hullField {x z : ℝ*} : z ∈ hullField D φ x ↔ z ∈ D.hull (range φ ∪ {x}) := Iff.rfl

variable (D φ) in
/-- The embedding of `k` in the least closed set that contains the image of `φ` and `x`. -/
def toHull (x : ℝ*) : k →+* hullField D φ x :=
  φ.codRestrict (hullField D φ x) fun a => subset_hull _ (Or.inl ⟨a, rfl⟩)

variable (D φ) in
@[simp] theorem coe_toHull (x : ℝ*) (a : k) : (toHull D φ x a : ℝ*) = φ a := rfl

variable (D φ) in
/-- The element `x` in the least closed set that contains the image of `φ` and `x`. -/
def newElem (x : ℝ*) : hullField D φ x := ⟨x, subset_hull _ (Or.inr rfl)⟩

variable (D φ) in
@[simp] theorem coe_newElem (x : ℝ*) : (newElem D φ x : ℝ*) = x := rfl

theorem JetData.Compatible.symm (h : D.Compatible φ ψ) : D.Compatible ψ φ :=
  ⟨fun a b => (h.lt_iff a b).symm, fun j i a b => (h.apply_eq_iff j i a b).symm⟩

/-- The least closed set that contains `A` and `x`, as the range of the embedding of its field. -/
theorem range_subtype_hullField (x : ℝ*) :
    range (hullField D φ x).subtype = D.hull (range φ ∪ {x}) := Subtype.range_coe

theorem closed_range_subtype (x : ℝ*) : D.Closed (range (hullField D φ x).subtype) := by
  rw [range_subtype_hullField]
  exact isJetClosed_hull (acl_isPregeometry ℝ*) _

/-- An enumeration of a finite set of points. -/
theorem exists_enumeration (Y : Finset D.Pt) : ∃ P : Fin Y.card → D.Pt, Function.Injective P ∧
    Finset.univ.image P = Y := by
  refine ⟨fun l => Y.equivFin.symm l, Subtype.val_injective.comp Y.equivFin.symm.injective, ?_⟩
  ext R
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨l, hl⟩ => hl ▸ (Y.equivFin.symm l).2, fun hR => ⟨Y.equivFin ⟨R, hR⟩, by simp⟩⟩

/-- A homomorphism from the hull of `A ∪ {x}` that is compatible with the inclusion maps every
solution over `x` with points in the hull to a solution over the image of `x`. -/
theorem sol_map_hull {x y : ℝ*} {τ : hullField D φ x →+* ℝ*}
    (hτ : D.Compatible (hullField D φ x).subtype τ) (hτa : ∀ a, τ (toHull D φ x a) = ψ a)
    (hτx : τ (newElem D φ x) = y) {n : ℕ} {idx : Fin n → J} {S : System k n}
    {q : Fin n → hullField D φ x} (hq : D.Sol φ idx S x fun l => q l) :
    D.Sol ψ idx S y fun l => τ (q l) := by
  have h := JetData.Sol.map (σ := (hullField D φ x).subtype) (τ := τ) (φ := φ) (ψ := ψ) (S := S)
    (idx := idx) hτ (closed_range_subtype x) (toHull D φ x) (fun _ => rfl) hτa
    (X := newElem D φ x) (q := q) hq
  rwa [hτx] at h

/-- An endomorphism of the hull of `A ∪ {x}` that fixes `A` and `x` is surjective. -/
theorem range_eq_hull_of_fix [Countable J] [Countable k] (hD : D.IsGeneric)
    (hA : D.Closed (range φ)) {x : ℝ*} (hx : x ∉ range φ) {θ : hullField D φ x →+* ℝ*}
    (hθ : D.Compatible (hullField D φ x).subtype θ) (hfix : ∀ a, θ (toHull D φ x a) = φ a)
    (hfix' : θ (newElem D φ x) = x) (hrange : range θ ⊆ D.hull (range φ ∪ {x})) :
    range θ = D.hull (range φ ∪ {x}) := by
  classical
  have hc := acl_isPregeometry ℝ*
  refine hrange.antisymm fun a ha => ?_
  obtain ⟨h, Y, hY, haY⟩ := (mem_hull_iff_isGood hc (hD.isGenericGeometry D) hA hx).1 ha
  obtain ⟨P, hP, hPY⟩ := exists_enumeration Y
  obtain ⟨S, -, hS, -⟩ := exists_system hD hA hx hP (hPY.symm ▸ hY) ∅ (by simp)
  -- the finite set of all solutions over `x`
  let T : Set (Fin Y.card → ℝ*) := {q | D.Sol φ (fun l => (P l).idx) S x q}
  have hTi : IsInternal T := (isInternal_sol D φ _ S).preimage
    (g := fun v q => v.elim x fun l => q l) fun v => by
      cases v with
      | none => exact isInternalFun_const x
      | some l => exact isInternalFun_apply l
  have hTH {q} (hq : q ∈ T) (l) : q l ∈ hullField D φ x := JetData.Sol.mem_hull hq hA hx l
  have hTf : T.Finite := hTi.finite_of_countable ((countable_pi fun _ => hD.countable_hull D
    ((countable_range φ).union (countable_singleton x))).mono fun q hq => hTH hq)
  -- `θ` permutes the solutions
  let g : T → T := fun q => ⟨fun l => θ ⟨q.1 l, hTH q.2 l⟩, sol_map_hull hθ hfix hfix' q.2⟩
  have hg : Function.Injective g := fun q q' hqq => Subtype.ext (funext fun l =>
    congrArg Subtype.val (θ.injective (congrFun (congrArg Subtype.val hqq) l)))
  have : Finite T := hTf.to_subtype
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective hg ⟨_, hS⟩
  have hq' (l) : θ ⟨q.1 l, hTH q.2 l⟩ = (P l).val := congrFun (congrArg Subtype.val hq) l
  -- so the image of `θ` contains everything
  refine acl_range_subset (hullField D φ x)
    (isJetClosed_hull (x := JetData.Pt.crd (D := D)) hc _).closure_subset θ
    ((acl ℝ*).monotone ?_ haY)
  rintro _ (⟨c, rfl⟩ | rfl | ⟨R, hR, i, -, rfl⟩)
  · exact ⟨_, hfix c⟩
  · exact ⟨_, hfix'⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hPY.symm ▸ hR)
    obtain ⟨c, -, hc'⟩ := hθ.exists_crd (closed_range_subtype x) (P l).idx ⟨q.1 l, hTH q.2 l⟩ i
    exact ⟨c, by rw [hc', hq' l]; rfl⟩

/-! ### The homomorphism on the hull -/

variable (D φ) in
/-- The points of the hull of `A ∪ {x}` outside of `A`. -/
def NewPt (x : ℝ*) : Type := {P : D.Pt // P.val ∈ D.hull (range φ ∪ {x}) ∧ P.val ∉ range φ}

/-- The values of the variables: `none` is the element `y`, and `some (P, i)` is the coordinate
number `i` of the point with the first coordinate `ζ P`. -/
def newVal {x : ℝ*} (y : ℝ*) (ζ : NewPt D φ x → ℝ*) : Option (NewPt D φ x × ℕ) → ℝ*
  | none => y
  | some (P, i) => crd D.F P.1.idx (ζ P) i

theorem countable_newPt [Countable J] [Countable k] (hD : D.IsGeneric) (x : ℝ*) :
    Countable (NewPt D φ x) := by
  have : Countable (D.hull (range φ ∪ {x})) := (hD.countable_hull D
    ((countable_range φ).union (countable_singleton x))).to_subtype
  refine Function.Injective.countable (β := J × D.hull (range φ ∪ {x}))
    (f := fun P => (P.1.idx, ⟨P.1.val, P.2.1⟩)) fun P Q hPQ => Subtype.ext ?_
  exact JetData.Pt.ext (congrArg Prod.fst hPQ)
    (congrArg Subtype.val (congrArg Prod.snd hPQ))

/-- Finitely many conditions on the signs of polynomials can be satisfied over `y`. -/
theorem exists_newVal_finset [Countable J] [Countable k] (hD : D.IsGeneric)
    (hA : D.Closed (range φ)) (hB : D.Closed (range ψ)) (hφψ : D.Compatible φ ψ) {x y : ℝ*}
    (hx : x ∉ range φ) (hxy : ∀ a, φ a < x ↔ ψ a < y) (hy : y ∉ range ψ)
    (T : Finset (MvPolynomial (Option (NewPt D φ x × ℕ)) k)) :
    ∃ ζ : NewPt D φ x → ℝ*, (∀ P, ζ P ∈ D.I P.1.idx) ∧ ∀ G ∈ T,
      (0 < MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G →
        0 < MvPolynomial.eval₂Hom ψ (newVal y ζ) G) ∧
      (MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G = 0 →
        MvPolynomial.eval₂Hom ψ (newVal y ζ) G = 0) := by
  classical
  have hc := acl_isPregeometry ℝ*
  -- one good set that contains all points that occur
  let Z : Finset (NewPt D φ x) := T.biUnion fun G => G.vars.biUnion fun v =>
    v.elim ∅ fun w => {w.1}
  have hZ : ∀ G ∈ T, ∀ P i, some (P, i) ∈ G.vars → P ∈ Z := fun G hG P i hv =>
    Finset.mem_biUnion.2 ⟨G, hG, Finset.mem_biUnion.2 ⟨_, hv, Finset.mem_singleton_self _⟩⟩
  obtain ⟨h₁, Y, hY, hZY⟩ := exists_isGood hc (hD.isGenericGeometry D) hA hx
    (Z.image Subtype.val) fun P hP => by
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hP
      exact Q.2
  obtain ⟨P, hP, hPY⟩ := exists_enumeration Y
  have hPZ : ∀ Q ∈ Z, ∃ l, P l = Q.1 := fun Q hQ => by
    have h1 := hZY (Finset.mem_image_of_mem _ hQ)
    rw [← hPY] at h1
    simpa using h1
  -- the polynomials as polynomials in the coordinates of the points `P l`
  let r : Option (NewPt D φ x × ℕ) → JVar Y.card := fun v => v.elim none fun w =>
    if h : ∃ l, P l = w.1.1 then some (h.choose, w.2) else none
  have hr (l : Fin Y.card) (Q : NewPt D φ x) (h : P l = Q.1) (i : ℕ) :
      r (some (Q, i)) = some (l, i) := by
    have h1 : ∃ m, P m = Q.1 := ⟨l, h⟩
    simp only [r, Option.elim, h1, ↓reduceDIte]
    rw [hP (h1.choose_spec.trans h.symm)]
  obtain ⟨h₂, hh₂⟩ := exists_order_finset (T.image (MvPolynomial.rename r))
  -- the values over `x`
  have hev : ∀ G ∈ T, jeval φ D.F (fun l => (P l).idx) x (fun l => (P l).val)
      (MvPolynomial.rename r G) = MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G := by
    intro G hG
    rw [jeval, MvPolynomial.eval₂Hom_rename]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    match v with
    | none => rfl
    | some (Q, i) =>
      obtain ⟨l, hl⟩ := hPZ Q (hZ G hG Q i hv)
      simp only [Function.comp_apply, hr l Q hl i, jval, newVal, hl]
  obtain ⟨S, hSpos, hS, hSgen⟩ := exists_system hD hA hx hP (h := max h₁ h₂)
    (hPY.symm ▸ hY.mono_order hc (le_max_left h₁ h₂))
    ((T.image (MvPolynomial.rename r)).filter fun G =>
      0 < jeval φ D.F (fun l => (P l).idx) x (fun l => (P l).val) G)
    fun G hG => (Finset.mem_filter.1 hG).2
  obtain ⟨q, hq⟩ := exists_sol_of_cut hD hA hB hφψ hx hxy hy ⟨_, hS⟩
  -- the new values
  let ζ : NewPt D φ x → ℝ* := fun Q => if h : ∃ l, P l = Q.1 then q h.choose else Q.1.val
  have hζ (l : Fin Y.card) (Q : NewPt D φ x) (h : P l = Q.1) : ζ Q = q l := by
    have h1 : ∃ m, P m = Q.1 := ⟨l, h⟩
    simp only [ζ, h1, ↓reduceDIte]
    rw [hP (h1.choose_spec.trans h.symm)]
  have hev' : ∀ G ∈ T, jeval ψ D.F (fun l => (P l).idx) y q (MvPolynomial.rename r G) =
      MvPolynomial.eval₂Hom ψ (newVal y ζ) G := by
    intro G hG
    rw [jeval, MvPolynomial.eval₂Hom_rename]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    match v with
    | none => rfl
    | some (Q, i) =>
      obtain ⟨l, hl⟩ := hPZ Q (hZ G hG Q i hv)
      simp only [Function.comp_apply, hr l Q hl i, jval, newVal, hζ l Q hl, hl]
  refine ⟨ζ, fun Q => ?_, fun G hG => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h : ∃ l, P l = Q.1
    · obtain ⟨l, hl⟩ := h
      rw [hζ l Q hl, ← hl]
      exact Ioo_subset_Icc_self (hq.mem l)
    · simp only [ζ, h, ↓reduceDIte]
      exact Q.1.mem
  · rw [← hev' G hG]
    refine hq.pos _ (hSpos.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hG, ?_⟩)
    rwa [hev G hG]
  · rw [← hev' G hG, ← RingHom.mem_ker]
    refine (Ideal.span_le.2 ?_) (hSgen _ (supported_jvars_mono (le_max_right h₁ h₂)
      (hh₂ _ (Finset.mem_image_of_mem _ hG))) ((hev G hG).trans h))
    rintro _ ⟨a, rfl⟩
    exact hq.eq_zero a

/-- All conditions on the signs of polynomials can be satisfied at the same time. -/
theorem exists_newVal [Countable J] [Countable k] (hD : D.IsGeneric)
    (hA : D.Closed (range φ)) (hB : D.Closed (range ψ)) (hφψ : D.Compatible φ ψ) {x y : ℝ*}
    (hx : x ∉ range φ) (hxy : ∀ a, φ a < x ↔ ψ a < y) (hy : y ∉ range ψ) :
    ∃ ζ : NewPt D φ x → ℝ*, (∀ P, ζ P ∈ D.I P.1.idx) ∧ ∀ G,
      (0 < MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G →
        0 < MvPolynomial.eval₂Hom ψ (newVal y ζ) G) ∧
      (MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G = 0 →
        MvPolynomial.eval₂Hom ψ (newVal y ζ) G = 0) := by
  classical
  have := countable_newPt (φ := φ) hD x
  let V := Option (NewPt D φ x × ℕ)
  have : Countable (MvPolynomial V k) :=
    Countable.of_equiv ((V →₀ ℕ) →₀ k) AddMonoidAlgebra.coeffEquiv.symm
  have hval (v : V) : IsInternalFun fun ζ : NewPt D φ x → ℝ* => newVal y ζ v := by
    match v with
    | none => exact isInternalFun_const y
    | some (P, 0) => exact isInternalFun_apply P
    | some (P, i + 1) => exact (isInternalFun_apply P).star (D.f P.1.idx i)
  have hpoly (G : MvPolynomial V k) := IsInternalFun.eval₂ ψ hval G
  let K : NewPt D φ x ⊕ MvPolynomial V k → Set (NewPt D φ x → ℝ*) := Sum.elim
    (fun P => {ζ | ζ P < D.a P.1.idx}ᶜ ∩ {ζ | (D.b P.1.idx : ℝ*) < ζ P}ᶜ)
    (fun G => {ζ | 0 < MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G →
        ζ ∈ {ζ | 0 < MvPolynomial.eval₂Hom ψ (newVal y ζ) G}} ∩
      {ζ | MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G = 0 →
        ζ ∈ {ζ | MvPolynomial.eval₂Hom ψ (newVal y ζ) G = 0}})
  have hK (i) : IsInternal (K i) := by
    cases i with
    | inl P =>
      exact ((isInternalFun_apply P).setOf_lt (isInternalFun_const _)).compl.inter
        ((isInternalFun_const _).setOf_lt (isInternalFun_apply P)).compl
    | inr G =>
      exact (((isInternalFun_const 0).setOf_lt (hpoly G)).imp _).inter
        (((hpoly G).setOf_eq (isInternalFun_const 0)).imp _)
  obtain ⟨ζ, hζ⟩ := IsInternal.exists_mem_of_countable hK fun s => by
    obtain ⟨ζ, h1, h2⟩ := exists_newVal_finset hD hA hB hφψ hx hxy hy
      (s.toRight : Finset (MvPolynomial V k))
    refine ⟨ζ, fun i hi => ?_⟩
    cases i with
    | inl P => exact ⟨not_lt.2 (h1 P).1, not_lt.2 (h1 P).2⟩
    | inr G => exact h2 G (Finset.mem_toRight.2 hi)
  exact ⟨ζ, fun P => ⟨not_lt.1 (hζ (.inl P)).1, not_lt.1 (hζ (.inl P)).2⟩, fun G => hζ (.inr G)⟩

/-- The hull of `A ∪ {x}` is the algebraic closure of the values of all polynomials. -/
theorem coe_hullField_eq_acl [Countable J] (hD : D.IsGeneric) (hA : D.Closed (range φ)) {x : ℝ*}
    (hx : x ∉ range φ) : (hullField D φ x : Set ℝ*) = acl ℝ* (range
      (MvPolynomial.eval₂Hom φ (newVal (D := D) (φ := φ) (x := x) x fun P => P.1.val))) := by
  have hc := acl_isPregeometry ℝ*
  have hcl : D.Closed (D.hull (range φ ∪ {x})) := isJetClosed_hull hc _
  refine Subset.antisymm (fun a ha => ?_) (((acl ℝ*).monotone ?_).trans hcl.closure_subset)
  · obtain ⟨h, Y, hY, haY⟩ := (mem_hull_iff_isGood hc (hD.isGenericGeometry D) hA hx).1 ha
    refine (acl ℝ*).monotone ?_ haY
    rintro _ (⟨c, rfl⟩ | rfl | ⟨R, hR, i, -, rfl⟩)
    · exact ⟨MvPolynomial.C c, by simp⟩
    · exact ⟨MvPolynomial.X none, by simp [newVal]⟩
    · exact ⟨MvPolynomial.X (some (⟨R, hY.mem_hull hc hA hx R hR, hY.notMem R hR⟩, i)),
        by simp [newVal, JetData.Pt.crd]⟩
  · rintro _ ⟨G, rfl⟩
    refine MvPolynomial.eval₂_mem (s := closedField hcl) (fun m _ => ?_) fun v => ?_
    · exact subset_hull _ (.inl ⟨_, rfl⟩)
    · match v with
      | none => exact subset_hull _ (.inr rfl)
      | some (P, i) => exact hcl.crd_mem P.1.idx P.2.1 i

/-- The homomorphism on the hull that is given by the solutions of systems. -/
theorem exists_ringHom_hull [Countable J] [Countable k] (hD : D.IsGeneric)
    (hA : D.Closed (range φ)) (hB : D.Closed (range ψ)) (hφψ : D.Compatible φ ψ) {x y : ℝ*}
    (hx : x ∉ range φ) (hxy : ∀ a, φ a < x ↔ ψ a < y) (hy : y ∉ range ψ) :
    ∃ τ : hullField D φ x →+* ℝ*, D.Compatible (hullField D φ x).subtype τ ∧
      (∀ a, τ (toHull D φ x a) = ψ a) ∧ τ (newElem D φ x) = y ∧
      range τ ⊆ D.hull (range ψ ∪ {y}) := by
  classical
  have hc := acl_isPregeometry ℝ*
  have hcl : D.Closed (D.hull (range φ ∪ {x})) := isJetClosed_hull hc _
  obtain ⟨ζ, hζI, hζ⟩ := exists_newVal hD hA hB hφψ hx hxy hy
  obtain ⟨τ, hτ⟩ := exists_ringHom_acl
    (MvPolynomial.eval₂Hom φ (newVal (D := D) (φ := φ) (x := x) x fun P => P.1.val))
    (MvPolynomial.eval₂Hom ψ (newVal y ζ)) (fun G => ⟨(hζ G).1, fun h => by
      rcases lt_trichotomy (MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G) 0 with
        h1 | h1 | h1
      · have h2 := (hζ (-G)).1 (by rw [map_neg]; exact neg_pos.2 h1)
        rw [map_neg] at h2
        exact absurd h (not_lt.2 (neg_pos.1 h2).le)
      · exact absurd h (by rw [(hζ G).2 h1]; exact lt_irrefl _)
      · exact h1⟩) (hullField D φ x) (coe_hullField_eq_acl hD hA hx)
  have hτ' (G) (a : hullField D φ x)
      (h : (a : ℝ*) = MvPolynomial.eval₂Hom φ (newVal x fun P => P.1.val) G) :
      τ a = MvPolynomial.eval₂Hom ψ (newVal y ζ) G := by
    obtain ⟨_, ha⟩ := a
    obtain rfl := h
    exact hτ G ha
  have hτa (a) : τ (toHull D φ x a) = ψ a :=
    (hτ' (MvPolynomial.C a) _ (by simp)).trans (by simp)
  have hτx : τ (newElem D φ x) = y :=
    (hτ' (MvPolynomial.X none) _ (by simp [newVal])).trans (by simp [newVal])
  have hmono : StrictMono τ := strictMono_of_acl_subset _ hcl.closure_subset τ
  -- `τ` is compatible with the functions
  have hF (j i) (a : hullField D φ x) :
      τ ⟨D.F j i a, hcl.F_mem j i a.2⟩ = D.F j i (τ a) := by
    by_cases haI : (a : ℝ*) ∈ D.I j
    · by_cases haA : (a : ℝ*) ∈ range φ
      · obtain ⟨b, hb⟩ := haA
        obtain ⟨c, hc'⟩ := hA.F_mem j i ⟨b, rfl⟩
        obtain rfl : toHull D φ x b = a := Subtype.ext hb
        have h2 : (⟨D.F j i (toHull D φ x b), hcl.F_mem j i (toHull D φ x b).2⟩ :
            hullField D φ x) = toHull D φ x c := Subtype.ext hc'.symm
        rw [h2, hτa, hτa]
        exact (hφψ.apply_eq_iff j i b c).1 hc'
      · let P : NewPt D φ x := ⟨⟨j, a, haI⟩, a.2, haA⟩
        have h1 : τ a = ζ P := (hτ' (MvPolynomial.X (some (P, 0))) a (by simp [newVal, P])).trans
          (by simp [newVal])
        rw [h1]
        exact (hτ' (MvPolynomial.X (some (P, i + 1))) _ (by simp [newVal, P])).trans
          (by simp [newVal, P])
    · have h1 : τ a ∉ D.I j := fun h => haI ⟨by
        have h2 := h.1
        rwa [← map_ratCast τ, hmono.le_iff_le] at h2, by
        have h2 := h.2
        rwa [← map_ratCast τ, hmono.le_iff_le] at h2⟩
      have h2 : (⟨D.F j i a, hcl.F_mem j i a.2⟩ : hullField D φ x) = 0 :=
        Subtype.ext (D.F_of_notMem haI)
      rw [D.F_of_notMem h1, h2, map_zero]
  have hcomp : D.Compatible (hullField D φ x).subtype τ := by
    refine ⟨fun a b => hmono.lt_iff_lt.symm, fun j i a b => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain rfl : b = ⟨D.F j i a, hcl.F_mem j i a.2⟩ := Subtype.ext h
      exact hF j i a
    · rw [← hF] at h
      exact congrArg Subtype.val (τ.injective h)
  refine ⟨τ, hcomp, hτa, hτx, ?_⟩
  -- the image of `τ` is in the hull of `B ∪ {y}`
  have hcl' : D.Closed (D.hull (range ψ ∪ {y})) := isJetClosed_hull hc _
  rintro _ ⟨a, rfl⟩
  obtain ⟨h, Y, hY, haY⟩ := (mem_hull_iff_isGood hc (hD.isGenericGeometry D) hA hx).1 a.2
  obtain ⟨P, hP, hPY⟩ := exists_enumeration Y
  obtain ⟨S, -, hS, -⟩ := exists_system hD hA hx hP (hPY.symm ▸ hY) ∅ (by simp)
  have hPH (l) : (P l).val ∈ hullField D φ x :=
    hY.mem_hull hc hA hx (P l) (hPY ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hS' := sol_map_hull hcomp hτa hτx (q := fun l => ⟨(P l).val, hPH l⟩) hS
  let T : Set (hullField D φ x) :=
    (hullField D φ x).subtype ⁻¹' (range φ ∪ ({x} ∪ D.E h Y))
  have hT : (hullField D φ x).subtype '' T = range φ ∪ ({x} ∪ D.E h Y) := by
    refine image_preimage_eq_of_subset ?_
    rw [range_subtype_hullField]
    rintro _ (⟨c, rfl⟩ | rfl | ⟨R, hR, i, -, rfl⟩)
    · exact subset_hull _ (.inl ⟨c, rfl⟩)
    · exact subset_hull _ (.inr rfl)
    · exact hcl.crd_mem R.idx (hY.mem_hull hc hA hx R hR) i
  have h1 : a ∈ acl _ T := (map_mem_acl_iff (hullField D φ x).subtype).1 (by rw [hT]; exact haY)
  refine hcl'.closure_subset ((acl ℝ*).monotone ?_ ((map_mem_acl_iff τ).2 h1))
  rintro _ ⟨c, hcT, rfl⟩
  rcases hcT with ⟨d, hd⟩ | hd | ⟨R, hR, i, -, hd⟩
  · obtain rfl : toHull D φ x d = c := Subtype.ext hd
    rw [hτa]
    exact subset_hull _ (.inl ⟨d, rfl⟩)
  · obtain rfl : c = newElem D φ x := Subtype.ext hd
    rw [hτx]
    exact subset_hull _ (.inr rfl)
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hPY.symm ▸ hR)
    obtain ⟨u, hu, hu'⟩ := hcomp.exists_crd (closed_range_subtype x) (P l).idx ⟨_, hPH l⟩ i
    obtain rfl : u = c := Subtype.ext (hu.trans hd.symm)
    rw [hu']
    exact hcl'.crd_mem _ (hS'.mem_hull hB hy l) i

/-- The extension of compatible embeddings to one more element. -/
theorem exists_extension [Countable J] [Countable k] (hD : D.IsGeneric)
    (hA : D.Closed (range φ)) (hB : D.Closed (range ψ)) (hφψ : D.Compatible φ ψ) {x y : ℝ*}
    (hx : x ∉ range φ) (hxy : ∀ a, φ a < x ↔ ψ a < y) (hy : y ∉ range ψ) :
    ∃ τ : hullField D φ x →+* ℝ*, D.Compatible (hullField D φ x).subtype τ ∧
      (∀ a, τ (toHull D φ x a) = ψ a) ∧ τ (newElem D φ x) = y ∧
      range τ = D.hull (range ψ ∪ {y}) := by
  obtain ⟨τ, hτ, hτa, hτx, hτr⟩ := exists_ringHom_hull hD hA hB hφψ hx hxy hy
  obtain ⟨σ, hσ, hσa, hσy, hσr⟩ := exists_ringHom_hull hD hB hA hφψ.symm hy
    (fun a => (hxy a).symm) hx
  refine ⟨τ, hτ, hτa, hτx, hτr.antisymm ?_⟩
  -- the composition of `σ` and `τ` fixes the image of `ψ` and `y`
  let σ' : hullField D ψ y →+* hullField D φ x :=
    σ.codRestrict (hullField D φ x) fun z => hσr ⟨z, rfl⟩
  have h1 (a : k) : σ' (toHull D ψ y a) = toHull D φ x a := Subtype.ext (hσa a)
  have h2 : σ' (newElem D ψ y) = newElem D φ x := Subtype.ext hσy
  have h := range_eq_hull_of_fix hD hB hy (θ := τ.comp σ')
    ⟨fun a b => (hσ.lt_iff a b).trans (hτ.lt_iff (σ' a) (σ' b)),
      fun j i a b => (hσ.apply_eq_iff j i a b).trans (hτ.apply_eq_iff j i (σ' a) (σ' b))⟩
    (fun a => (congrArg τ (h1 a)).trans (hτa a)) ((congrArg τ h2).trans hτx)
    (by rintro _ ⟨z, rfl⟩; exact hτr ⟨σ' z, rfl⟩)
  rw [← h]
  rintro _ ⟨z, rfl⟩
  exact ⟨σ' z, rfl⟩

end GenericJets
