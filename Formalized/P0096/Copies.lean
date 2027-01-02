module

public import Formalized.P0096.BaseChange

/-!
# P0096: generic copies of a point

Let `ψ` be a homomorphism of a field `N` into an ultrapower of a subfield `A` that is the identity
on `A`. Let `(t, w)` be a tuple in `N` that is a generic point over `A` of a hypersurface. By
iteration of the ultrapower, one gets as many copies of `(t, w)` as one likes in an extension field
of `A`, such that each copy is generic over the field `N` and the copies before it. This replaces
the choice of independent generic points in an elementary extension in the proof of
[CFT, Proposition 5.11].

## Main definitions

* `P0096.mapUP U j`: the homomorphism of ultrapowers that is induced by a homomorphism `j`.

## Main statements

* `P0096.GenPt.map_iff`, `P0096.GenPt.image`, `P0096.GenPt.of_linDisj`: generic points under
  homomorphisms and under linearly disjoint extensions of the base field.
* `P0096.GeneralTypeCore.exists_copies`.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

/-! ### Generic points under homomorphisms -/

section GenPt

variable {F L : Subfield Ω} {r d s : ℕ} {α : Fin s → Fin r → ℕ} {κ : Fin s → Fin d}
  {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}

theorem map_sup_closure (j : Ω →+* Ω') (F : Subfield Ω) (S : Set Ω) :
    (F ⊔ Subfield.closure S).map j = F.map j ⊔ Subfield.closure (j '' S) := by
  rw [Subfield.map_sup, RingHom.map_field_closure]

theorem algebraicIndependent_map_iff (j : Ω →+* Ω') {σ : Type*} {F : Subfield Ω} {t : σ → Ω} :
    AlgebraicIndependent (F.map j) (fun i ↦ j (t i)) ↔ AlgebraicIndependent F t := by
  let f : F →+* F.map j := (j.comp F.subtype).codRestrict (F.map j) fun x ↦ ⟨x, x.2, rfl⟩
  have hf : Function.Bijective f :=
    ⟨f.injective, fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  exact algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.ofBijective f hf) j j.injective
    (RingHom.ext fun _ ↦ rfl)

/-- Generic points are mapped to generic points. -/
theorem GenPt.map_iff (j : Ω →+* Ω') :
    GenPt (F.map j) α κ (fun i ↦ j (e i)) (fun i ↦ j (t i)) (j w) ↔ GenPt F α κ e t w := by
  have h1 : ∀ {A : Subfield Ω} {x : Ω}, j x ∈ A.map j ↔ x ∈ A := fun {A x} ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ j.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have h2 : AlgebraicIndependent (F.map j) (fun i ↦ j (t i)) ↔ AlgebraicIndependent F t :=
    algebraicIndependent_map_iff j
  have h3 : LinearIndependent ↥(F.map j ⊔ Subfield.closure (Set.range fun i ↦ j (t i)))
      (fun i : Fin d ↦ j w ^ (i : ℕ)) ↔
      LinearIndependent ↥(F ⊔ Subfield.closure (Set.range t)) (fun i : Fin d ↦ w ^ (i : ℕ)) := by
    have h4 : F.map j ⊔ Subfield.closure (Set.range fun i ↦ j (t i)) =
        (F ⊔ Subfield.closure (Set.range t)).map j := by
      rw [map_sup_closure, ← Set.range_comp]
      rfl
    rw [h4, linInd_iff, linInd_iff]
    constructor
    · intro h g hg hs i
      refine j.injective ((h (fun i ↦ j (g i)) (fun i ↦ ⟨_, hg i, rfl⟩) ?_ i).trans j.map_zero.symm)
      rw [← map_zero j, ← hs, map_sum]
      simp
    · intro h g hg hs i
      choose g' hg' hgg' using hg
      rw [← hgg', h g' hg' (j.injective ?_) i, map_zero]
      rw [map_zero, ← hs, map_sum]
      simp [hgg']
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨fun i ↦ h1.1 (a i), h2.1 b, j.injective ?_, h3.1 d⟩
    rw [map_zero, ← hyp_hom, c]
  · rintro ⟨a, b, c, d⟩
    refine ⟨fun i ↦ h1.2 (a i), h2.2 b, ?_, h3.2 d⟩
    rw [hyp_hom, c, map_zero]

/-- The image of a generic point under a homomorphism of a field that contains it. -/
theorem GenPt.image {N : Subfield Ω} {g : Ω → Ω'} (h : GenPt F α κ e t w)
    (hg : HomOn g (N : Set Ω)) (hF : F ≤ N) (ht : ∀ i, t i ∈ N) (hw : w ∈ N) :
    GenPt (hg.mono hF).image α κ (fun i ↦ g (e i)) (fun i ↦ g (t i)) (g w) := by
  let F₀ : Subfield N := F.comap N.subtype
  have h1 : F₀.map N.subtype = F := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hF hx⟩, hx, rfl⟩⟩
  have h2 : F₀.map hg.toFieldHom = (hg.mono hF).image := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hF hx⟩, hx, rfl⟩
  have h3 : GenPt F₀ α κ (fun i ↦ (⟨e i, hF (h.coef i)⟩ : N)) (fun i ↦ ⟨t i, ht i⟩) ⟨w, hw⟩ := by
    refine (GenPt.map_iff N.subtype).1 ?_
    rw [h1]
    exact h
  have h4 := (GenPt.map_iff hg.toFieldHom).2 h3
  rw [h2] at h4
  exact h4

/-- A generic point over `F` is a generic point over every field that is linearly disjoint from the
field that it generates. -/
theorem GenPt.of_linDisj (h : GenPt F α κ e t w) (hL : F ≤ L)
    (hd : LinDisj F (F ⊔ Subfield.closure (insert w (Set.range t))) L) : GenPt L α κ e t w := by
  have ht : ∀ i, t i ∈ F ⊔ Subfield.closure (insert w (Set.range t)) := fun i ↦
    mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hle : F ⊔ Subfield.closure (Set.range t) ≤
      F ⊔ Subfield.closure (insert w (Set.range t)) :=
    sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) F
  refine ⟨fun i ↦ hL (h.coef i), hd.algebraicIndependent ht h.ind, h.root, ?_⟩
  have h1 := hd.base le_sup_left hle hL
  have h2 := h1 d _ (fun i ↦ Subfield.pow_mem _ (mem_sup_closure (Set.mem_insert _ _)) _) h.irr
  refine linInd_mono (sup_le le_sup_right ?_) h2
  exact (le_sup_right : _ ≤ F ⊔ Subfield.closure (Set.range t)).trans le_sup_left

end GenPt

/-! ### Homomorphisms of ultrapowers -/

section Map

variable {ι : Type} (U : Ultrafilter ι) (j : Ω →+* Ω')

theorem germ_rep_apply (x : UP U Ω) (f : ι → Ω) (hf : germ U f = x) :
    germ U (fun i ↦ j (rep x i)) = germ U fun i ↦ j (f i) := by
  subst hf
  exact germ_eq.2 ((rep_germ f).mono fun i hi ↦ by rw [hi])

/-- The homomorphism of ultrapowers that is induced by a homomorphism of fields. -/
noncomputable def mapUP : UP U Ω →+* UP U Ω' where
  toFun x := germ U fun i ↦ j (rep x i)
  map_one' := by
    rw [germ_rep_apply U j 1 1 (map_one _), ← map_one (germ U)]
    exact congrArg (germ U) (funext fun _ ↦ map_one j)
  map_zero' := by
    rw [germ_rep_apply U j 0 0 (map_zero _), ← map_zero (germ U)]
    exact congrArg (germ U) (funext fun _ ↦ map_zero j)
  map_add' x y := by
    rw [germ_rep_apply U j (x + y) (rep x + rep y) (by rw [map_add, germ_rep, germ_rep]),
      ← map_add]
    exact congrArg (germ U) (funext fun _ ↦ map_add j _ _)
  map_mul' x y := by
    rw [germ_rep_apply U j (x * y) (rep x * rep y) (by rw [map_mul, germ_rep, germ_rep]),
      ← map_mul]
    exact congrArg (germ U) (funext fun _ ↦ map_mul j _ _)

theorem mapUP_germ (f : ι → Ω) : mapUP U j (germ U f) = germ U fun i ↦ j (f i) :=
  germ_rep_apply U j _ f rfl

theorem mapUP_cst (x : Ω) : mapUP U j (cst U x) = cst U (j x) := mapUP_germ U j _

theorem mapUP_mem {A : Subfield Ω} {x : UP U Ω} (hx : x ∈ prodField U fun _ ↦ A) :
    mapUP U j x ∈ prodField U fun _ ↦ A.map j := by
  obtain ⟨f, hf, rfl⟩ := exists_rep hx
  rw [mapUP_germ]
  exact germ_mem_prodField.2 (Eventually.of_forall fun i ↦ ⟨f i, hf i, rfl⟩)

end Map

/-! ### Copies -/

namespace GeneralTypeCore

variable {G : GeneralTypeCore}

/-- Let `ψ` be a homomorphism of `N` into an ultrapower of `A` that is the identity on `A`, and let
`(t, w)` be a generic point over `A` in `N`. Then `n` generic copies of `(t, w)` exist in an
extension `A'` of `A`. -/
theorem exists_copies [CharZero Ω] [IsAlgClosed Ω] {k N L A : Subfield Ω} [IsAlgClosed k]
    (hkL : k ≤ L) (hAN : A ≤ N) (hL : G.Adm L N) {ι : Type} {U : Ultrafilter ι} {ψ : Ω → UP U Ω}
    (hψ : HomOn ψ (N : Set Ω)) (hψA : ∀ x ∈ N, ψ x ∈ prodField U fun _ ↦ A)
    (hψc : ∀ x ∈ A, ψ x = cst U x) {r d s : ℕ} {α : Fin s → Fin r → ℕ} {κ : Fin s → Fin d}
    {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω} (h : GenPt A α κ e t w) (ht : ∀ i, t i ∈ N)
    (hw : w ∈ N) (n : ℕ) :
    ∃ (Ω' : Type) (_ : Field Ω') (_ : CharZero Ω') (_ : IsAlgClosed Ω') (j : Ω →+* Ω')
      (N' L' A' : Subfield Ω') (T : ℕ → Fin r → Ω') (W : ℕ → Ω'),
      G.Adm L' N' ∧ N.map j ≤ N' ∧ L.map j ≤ L' ∧ A' ≤ N' ∧ A.map j ≤ A' ∧
      (∀ x, j x ∈ A' ⊔ L' → x ∈ A ⊔ L) ∧ (∀ i < n, (∀ l, T i l ∈ A') ∧ W i ∈ A') ∧
      ∀ i < n, GenPt ((⊤ : Subfield Ω).map j ⊔
        Subfield.closure (⋃ m < i, insert (W m) (Set.range (T m)))) α κ (fun l ↦ j (e l))
          (T i) (W i) := by
  induction n with
  | zero =>
    refine ⟨Ω, inferInstance, inferInstance, inferInstance, RingHom.id Ω, N, L, A, fun _ ↦ t,
      fun _ ↦ w, hL, ?_, ?_, hAN, ?_, fun x hx ↦ hx, by simp, by simp⟩ <;>
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
  | succ n ih =>
    obtain ⟨Ω', _, _, _, j, N', L', A', T, W, hL', hN, hLL, hAN', hA, hmem, hT, hgen⟩ := ih
    let j' : Ω →+* UP U Ω' := (cst U).comp j
    let χ : Ω → UP U Ω' := fun x ↦ mapUP U j (ψ x)
    have hχ : HomOn χ (N : Set Ω) := HomOn.comp (S' := Set.univ) (homOn_of_hom (mapUP U j) _) hψ
      fun _ _ ↦ trivial
    have hχA : ∀ x ∈ N, χ x ∈ prodField U fun _ ↦ A.map j := fun x hx ↦ mapUP_mem U j (hψA x hx)
    have hχc : ∀ x ∈ A, χ x = j' x := fun x hx ↦ by
      change mapUP U j (ψ x) = _
      rw [hψc x hx, mapUP_cst]
      rfl
    have hmono : ∀ {B C : Subfield Ω'}, B ≤ C → B.map (cst U) ≤ C.map (cst U) := by
      rintro B C hBC _ ⟨x, hx, rfl⟩
      exact ⟨x, hBC hx, rfl⟩
    have hup : ∀ {B : Subfield Ω} {C : Subfield Ω'}, B.map j ≤ C →
        B.map j' ≤ prodField U fun _ ↦ C := by
      rintro B C hBC _ ⟨x, hx, rfl⟩
      exact cst_mem_prodField.2 (hBC ⟨x, hx, rfl⟩)
    -- the new point is generic over all constants
    have himg : (hχ.mono hAN).image = (A.map j).map (cst U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hχc x hx]
        exact ⟨j x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hχc x hx⟩
    have hnew : GenPt ((⊤ : Subfield Ω').map (cst U)) α κ (fun l ↦ j' (e l)) (fun l ↦ χ (t l))
        (χ w) := by
      have h1 := h.image hχ hAN ht hw
      rw [himg] at h1
      have h2 : (fun l ↦ χ (e l)) = fun l ↦ j' (e l) := funext fun l ↦ hχc _ (h.coef l)
      rw [h2] at h1
      refine h1.of_linDisj (hmono le_top) ((linDisj_prodField_cst U (A.map j)).mono_left ?_)
      refine sup_closure_le.2 ⟨map_cst_le fun x hx ↦ Eventually.of_forall fun _ ↦ hx, ?_⟩
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact hχA w hw
      · exact hχA _ (ht l)
    refine ⟨UP U Ω', inferInstance, inferInstance, inferInstance, j', prodField U fun _ ↦ N',
      prodField U fun _ ↦ L', prodField U fun _ ↦ A',
      fun i l ↦ if i < n then cst U (T i l) else χ (t l),
      fun i ↦ if i < n then cst U (W i) else χ w, ?_, hup hN, hup hLL,
      prodField_mono (Eventually.of_forall fun _ ↦ hAN'), hup hA, fun x hx ↦ ?_, fun i hi ↦ ?_,
      fun i hi ↦ ?_⟩
    · have hk' : k.map j ≤ L' := by
        rintro _ ⟨x, hx, rfl⟩
        exact hLL ⟨x, hkL hx, rfl⟩
      exact Adm.prod (k₀ := k.map j) (Eventually.of_forall fun _ ↦ hk')
        (Eventually.of_forall fun _ ↦ hL')
    · have h1 : (prodField U fun _ ↦ A') ⊔ (prodField U fun _ ↦ L') ≤
          prodField U fun _ ↦ A' ⊔ L' :=
        sup_le (prodField_mono (Eventually.of_forall fun _ ↦ le_sup_left))
          (prodField_mono (Eventually.of_forall fun _ ↦ le_sup_right))
      exact hmem x (cst_mem_prodField.1 (h1 hx))
    · by_cases hin : i < n
      · simp only [hin, ite_true]
        exact ⟨fun l ↦ cst_mem_prodField.2 ((hT i hin).1 l), cst_mem_prodField.2 (hT i hin).2⟩
      · simp only [hin, ite_false]
        have h1 : (prodField U fun _ ↦ A.map j) ≤ prodField U fun _ ↦ A' :=
          prodField_mono (Eventually.of_forall fun _ ↦ hA)
        exact ⟨fun l ↦ h1 (hχA _ (ht l)), h1 (hχA _ hw)⟩
    · -- the field generated by the points before
      have hS : ∀ i ≤ n, (⊤ : Subfield Ω).map j' ⊔ Subfield.closure (⋃ m < i,
          insert (if m < n then cst U (W m) else χ w)
            (Set.range fun l ↦ if m < n then cst U (T m l) else χ (t l))) =
          ((⊤ : Subfield Ω).map j ⊔
            Subfield.closure (⋃ m < i, insert (W m) (Set.range (T m)))).map (cst U) := by
        intro i hi
        rw [map_sup_closure, Subfield.map_map, Set.image_iUnion₂]
        congr 2
        refine Set.iUnion₂_congr fun m hm ↦ ?_
        have hmn : m < n := hm.trans_le hi
        simp only [hmn, ite_true]
        rw [Set.image_insert_eq, ← Set.range_comp]
        rfl
      by_cases hin : i < n
      · simp only [hin, ite_true]
        rw [hS i hin.le]
        exact (GenPt.map_iff (cst U)).2 (hgen i hin)
      · obtain rfl : i = n := by omega
        simp only [lt_irrefl, ite_false]
        rw [hS i le_rfl]
        refine hnew.mono (hmono le_top) fun l ↦ ⟨j (e l), ?_, rfl⟩
        exact (le_sup_left : (⊤ : Subfield Ω).map j ≤ _) ⟨e l, trivial, rfl⟩

end GeneralTypeCore

end P0096
