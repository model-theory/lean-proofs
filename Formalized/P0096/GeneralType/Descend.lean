module

public import Formalized.P0096.GeneralType.Algebraic
public import Formalized.P0096.GeneralType.Poles

/-!
# P0096: general type descends to smaller base fields

Let `L` be an extension of `F` that is linearly disjoint from `E` over `F`. If the extension
`L ⊔ E` of `L` is of general type, then the extension `E` of `F` is of general type. The field `L`
is algebraic over a field `F(Λ)` with a set `Λ` that is algebraically independent over `F`, and
there are three steps.

* The extension `E(Λ)` of `F(Λ)` is of general type, by the statement on algebraic extensions.
* Finitely many regular forms are defined over `E(T)` for a finite subset `T` of `Λ`, and they are
  regular over `F(T)`. So the extension `E(T)` of `F(T)` is of general type.
* The elements of `T` are removed one after the other, by the statement on transcendental
  extensions.

## Main statements

* `P0096.IsGeneralType.descend`.
-/

@[expose] public section

namespace P0096

variable {Ω : Type} [Field Ω] {F L E : Subfield Ω}

/-- Finite generation descends. -/
theorem exists_fg_of_linDisj (hFL : F ≤ L) (hFE : F ≤ E) (h : LinDisj F E L)
    (hfg : ∃ S : Finset Ω, L ⊔ E = L ⊔ Subfield.closure S) :
    ∃ S : Finset Ω, E = F ⊔ Subfield.closure S := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have h1 : L ⊔ E = Subfield.closure ((L : Set Ω) ∪ E) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  have hSK : (S : Set Ω) ⊆ Subfield.closure ((L : Set Ω) ∪ E) := by
    intro x hx
    rw [← h1, hS]
    exact mem_sup_closure hx
  obtain ⟨R, hR, hSR⟩ := exists_finset_subset_closure S.finite_toSet hSK
  let R₁ := R.filter (· ∈ E)
  let E₀ := F ⊔ Subfield.closure (R₁ : Set Ω)
  have hE₀ : E₀ ≤ E := sup_closure_le.2 ⟨hFE, fun x hx ↦
    (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2⟩
  have h2 : L ⊔ E ≤ E₀ ⊔ L := by
    rw [hS]
    refine sup_le le_sup_right (Subfield.closure_le.2 fun x hx ↦ ?_)
    refine (Subfield.closure_le.2 fun y hy ↦ ?_ : Subfield.closure (R : Set Ω) ≤ _) (hSR hx)
    rcases hR hy with h3 | h3
    · exact (le_sup_right : L ≤ E₀ ⊔ L) h3
    · exact (le_sup_left : E₀ ≤ E₀ ⊔ L)
        (mem_sup_closure (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, h3⟩)))
  refine ⟨R₁, le_antisymm (fun x hx ↦ ?_) hE₀⟩
  exact (h.base (le_sup_left : F ≤ E₀) hE₀ hFL).mem_of_mem hx (h2 ((le_sup_right : E ≤ L ⊔ E) hx))

theorem sup_eq_of_fg (hFL : F ≤ L) {S : Finset Ω} (hS : E = F ⊔ Subfield.closure S) :
    L ⊔ E = L ⊔ Subfield.closure S := by
  rw [hS, ← sup_assoc, sup_eq_left.2 hFL]

section Descend

variable [CharZero Ω]

theorem exists_coord_of_fg (hFE : F ≤ E) (hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S) :
    ∃ (d : ℕ) (t : Fin d → Ω) (δ : Fin d → Ω → Ω), Coord F E t δ := by
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨T, hTS, hTi, hTalg⟩ := exists_algebraicIndependent_subset F S
  obtain ⟨t, htT, hti⟩ := exists_enum T
  have hSE : (S : Set Ω) ⊆ E := by
    intro x hx
    rw [hS]
    exact mem_sup_closure hx
  obtain ⟨δ, hδ⟩ := exists_coord hFE (t := t) (fun i ↦ by
    have h1 : t i ∈ (T : Set Ω) := htT ▸ Set.mem_range_self i
    exact hSE (hTS h1)) (hti F hTi) fun x hx ↦ by
      rw [htT]
      refine isAlgebraic_sup_closure hTalg (S := S) ?_
      rw [hS] at hx
      exact (sup_le_sup_right (le_sup_left : F ≤ F ⊔ Subfield.closure (T : Set Ω))
        (Subfield.closure (S : Set Ω))) hx
  exact ⟨_, t, δ, hδ⟩

/-- Coordinates stay coordinates in a linearly disjoint extension of the base field. -/
theorem Coord.exists_sup {d : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω} (hC : Coord F E t δ)
    (hFL : F ≤ L) (h : LinDisj F E L) : ∃ δ', Coord L (L ⊔ E) t δ' := by
  refine exists_coord le_sup_left (fun i ↦ (le_sup_right : E ≤ L ⊔ E) (hC.mem i))
    (h.algebraicIndependent hC.mem hC.algebraicIndependent) fun x hx ↦ ?_
  let K := L ⊔ Subfield.closure (Set.range t)
  have h1 : ∀ a ∈ K ⊔ Subfield.closure (E : Set Ω), IsAlgebraic K a := fun a ha ↦
    isAlgebraic_sup_closure (fun z hz ↦ isAlgebraic_mono (sup_le_sup_right hFL _) (hC.alg z hz)) ha
  refine h1 x ((?_ : L ⊔ E ≤ _) hx)
  rw [Subfield.closure_eq]
  exact sup_le_sup_right le_sup_left _

/-- Algebraic extensions of the base field. -/
theorem IsGeneralType.descend_algebraic (hFL : F ≤ L) (hL : ∀ x ∈ L, IsAlgebraic F x)
    (hFE : F ≤ E) (h : LinDisj F E L) (hG : IsGeneralType L (L ⊔ E)) : IsGeneralType F E := by
  have hfg := exists_fg_of_linDisj hFL hFE h hG.1
  obtain ⟨d, t, δ, hC⟩ := exists_coord_of_fg hFE hfg
  obtain ⟨δ', hC'⟩ := hC.exists_sup hFL h
  exact hG.descend_of hFL h hfg hC hC' fun m g hg ↦ regForm_algebraic hFL hL hC hfg hC' hg

/-- Extensions of the base field by one transcendental element. -/
theorem IsGeneralType.descend_simple {l : Ω} (hl : Transcendental E l) (hFE : F ≤ E)
    (hG : IsGeneralType (F ⊔ Subfield.closure {l}) ((F ⊔ Subfield.closure {l}) ⊔ E)) :
    IsGeneralType F E := by
  have hFL : F ≤ F ⊔ Subfield.closure {l} := le_sup_left
  have h : LinDisj F E (F ⊔ Subfield.closure {l}) := by
    have h1 := linDisj_of_algebraicIndependent hFE (t := fun _ : Fin 1 ↦ l)
      (algebraicIndependent_unique_type_iff.2 hl)
    rw [Set.range_const] at h1
    exact h1.symm hFL hFE
  have hfg := exists_fg_of_linDisj hFL hFE h hG.1
  obtain ⟨d, t, δ, hC⟩ := exists_coord_of_fg hFE hfg
  obtain ⟨δ', hC'⟩ := hC.exists_sup hFL h
  exact hG.descend_of hFL h hfg hC hC' fun m g hg ↦ regForm_transcendental rfl hl hC hC' hfg hg

/-- Extensions of the base field by finitely many algebraically independent elements. -/
theorem IsGeneralType.descend_finset (hFE : F ≤ E) (T : Finset Ω)
    (hT : AlgebraicIndependent E fun x : T ↦ (x : Ω))
    (hG : IsGeneralType (F ⊔ Subfield.closure T) ((F ⊔ Subfield.closure T) ⊔ E)) :
    IsGeneralType F E := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Subfield.closure_empty, sup_bot_eq, sup_eq_right.2 hFE] at hG
    exact hG
  | insert a T ha ih =>
    refine ih (hT.comp (fun x : T ↦ (⟨x, Finset.mem_insert_of_mem x.2⟩ : ↥(insert a T)))
      fun x y hxy ↦ Subtype.ext (congrArg (fun z : ↥(insert a T) ↦ (z : Ω)) hxy)) ?_
    let F₁ := F ⊔ Subfield.closure (T : Set Ω)
    have h1 : F ⊔ Subfield.closure ((insert a T : Finset Ω) : Set Ω) =
        F₁ ⊔ Subfield.closure {a} := by
      rw [Finset.coe_insert, sup_closure_insert]
    have h2 : (F₁ ⊔ Subfield.closure {a}) ⊔ E = (F₁ ⊔ Subfield.closure {a}) ⊔ (F₁ ⊔ E) := by
      refine le_antisymm (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le ?_ ?_))
      · exact le_sup_left.trans le_sup_left
      · exact le_sup_right
    rw [h1, h2] at hG
    refine hG.descend_simple ?_ le_sup_left
    -- the element `a` is transcendental over `E(T)`
    have h3 := transcendental_of_algebraicIndependent hT
      (s := {x : ↥(insert a T) | (x : Ω) ∈ T}) (j := ⟨a, Finset.mem_insert_self a T⟩) ha
    refine fun h4 ↦ h3 (isAlgebraic_mono ?_ h4)
    refine sup_le (sup_closure_le.2 ⟨hFE.trans le_sup_left, fun x hx ↦ mem_sup_closure ?_⟩)
      le_sup_left
    exact ⟨⟨x, Finset.mem_insert_of_mem hx⟩, hx, rfl⟩

omit [CharZero Ω] in
/-- An element that is algebraic over `F(X)` is algebraic over `F(R)` for a finite subset `R` of
`X`. -/
theorem exists_finset_isAlgebraic_closure {X : Set Ω} {x : Ω}
    (hx : IsAlgebraic ↥(F ⊔ Subfield.closure X) x) :
    ∃ R : Finset Ω, (R : Set Ω) ⊆ X ∧ IsAlgebraic ↥(F ⊔ Subfield.closure (R : Set Ω)) x := by
  classical
  obtain ⟨S, hS, hxS⟩ := exists_finset_isAlgebraic F (F' := F ⊔ Subfield.closure X) (T := ∅)
    (isAlgebraic_mono le_sup_left hx)
  rw [Set.union_empty] at hxS
  have h1 : F ⊔ Subfield.closure X = Subfield.closure ((F : Set Ω) ∪ X) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  obtain ⟨R, hR, hSR⟩ := exists_finset_subset_closure (S := (F : Set Ω) ∪ X) S.finite_toSet
    fun y hy ↦ h1 ▸ hS hy
  refine ⟨R.filter (· ∈ X), fun y hy ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2,
    isAlgebraic_mono (sup_closure_le.2 ⟨le_sup_left, fun y hy ↦ ?_⟩) hxS⟩
  refine (Subfield.closure_le.2 fun z hz ↦ ?_ : Subfield.closure (R : Set Ω) ≤ _) (hSR hy)
  rcases hR hz with h2 | h2
  · exact (le_sup_left : F ≤ _) h2
  · exact mem_sup_closure (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, h2⟩))

omit [CharZero Ω] in
theorem exists_finset_mem_sup {X : Set Ω} {x : Ω} (hx : x ∈ E ⊔ Subfield.closure X) :
    ∃ R : Finset Ω, (R : Set Ω) ⊆ X ∧ x ∈ E ⊔ Subfield.closure (R : Set Ω) := by
  classical
  have h1 : E ⊔ Subfield.closure X = Subfield.closure ((E : Set Ω) ∪ X) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [h1] at hx
  obtain ⟨R, hR, hxR⟩ := exists_finset_mem_closure hx
  refine ⟨R.filter (· ∈ X), fun y hy ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2, ?_⟩
  refine (Subfield.closure_le.2 fun z hz ↦ ?_ : Subfield.closure (R : Set Ω) ≤ _) hxR
  rcases hR hz with h2 | h2
  · exact (le_sup_left : E ≤ _) h2
  · exact mem_sup_closure (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, h2⟩))

/-- Extensions of the base field by algebraically independent elements: finitely many of these
elements are enough. -/
theorem IsGeneralType.exists_finset (hFE : F ≤ E) {Λ : Set Ω}
    (hΛ : AlgebraicIndependent E fun x : Λ ↦ (x : Ω))
    (hG : IsGeneralType (F ⊔ Subfield.closure Λ) ((F ⊔ Subfield.closure Λ) ⊔ E)) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ Λ ∧
      IsGeneralType (F ⊔ Subfield.closure T) ((F ⊔ Subfield.closure T) ⊔ E) := by
  classical
  let F' := F ⊔ Subfield.closure Λ
  have hFF' : F ≤ F' := le_sup_left
  have hdisj : LinDisj F E F' := by
    have h1 := linDisj_of_algebraicIndependent hFE hΛ
    rw [Subtype.range_coe] at h1
    exact h1.symm hFF' hFE
  have hfg := exists_fg_of_linDisj hFF' hFE hdisj hG.1
  obtain ⟨d, t, δ, hC⟩ := exists_coord_of_fg hFE hfg
  obtain ⟨δ', hC'⟩ := hC.exists_sup hFF' hdisj
  obtain ⟨m, hm, halg⟩ := hG.coord hC'
  let Q : Set Ω := {f | ∃ g g', RegForm F' (F' ⊔ E) δ' m g ∧ RegForm F' (F' ⊔ E) δ' m g' ∧
    g' ≠ 0 ∧ f = g / g'}
  have hQ : formField F' (F' ⊔ E) δ' m = F ⊔ Subfield.closure (Λ ∪ Q) := by
    rw [Subfield.closure_union, ← sup_assoc]
    rfl
  have hE' : F' ⊔ E = E ⊔ Subfield.closure Λ := by
    rw [sup_assoc, sup_comm (Subfield.closure Λ), ← sup_assoc, sup_eq_right.2 hFE]
  -- finitely many elements of `Λ` and quotients of regular forms
  choose R hR hRalg using fun i ↦ exists_finset_isAlgebraic_closure
    (hQ ▸ halg _ ((le_sup_right : E ≤ F' ⊔ E) (hC.mem i)))
  choose! G G' hG1 hG2 hG0 hGe using fun f (hf : f ∈ Q) ↦ hf
  have hN : ∀ x ∈ F' ⊔ E, ∃ N : Finset Ω, (N : Set Ω) ⊆ Λ ∧
      x ∈ E ⊔ Subfield.closure (N : Set Ω) := fun x hx ↦ exists_finset_mem_sup (hE' ▸ hx)
  choose! N hNΛ hNx using hN
  let R' := Finset.univ.biUnion R
  have hR' : ∀ y ∈ R', y ∈ Λ ∨ y ∈ Q := by
    intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hy
    exact hR i hi
  let T := R'.filter (· ∈ Λ) ∪ (R'.filter (· ∈ Q)).biUnion fun f ↦ N (G f) ∪ N (G' f)
  have hTΛ : (T : Set Ω) ⊆ Λ := by
    intro y hy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h1 | h1
    · exact (Finset.mem_filter.1 h1).2
    · obtain ⟨f, hf, hyf⟩ := Finset.mem_biUnion.1 h1
      have hfQ := (Finset.mem_filter.1 hf).2
      rcases Finset.mem_union.1 hyf with h2 | h2
      · exact hNΛ _ (hG1 f hfQ).1 h2
      · exact hNΛ _ (hG2 f hfQ).1 h2
  let F₀ := F ⊔ Subfield.closure (T : Set Ω)
  have hFF₀ : F ≤ F₀ := le_sup_left
  have hF₀F' : F₀ ≤ F' := sup_le_sup_left (Subfield.closure_mono hTΛ) F
  obtain ⟨δ₀, hC₀⟩ := hC.exists_sup hFF₀ (hdisj.mono_right hF₀F')
  have hfg₀ : ∃ S : Finset Ω, F₀ ⊔ E = F₀ ⊔ Subfield.closure S := by
    obtain ⟨S, hS⟩ := hfg
    exact ⟨S, sup_eq_of_fg hFF₀ hS⟩
  -- the other elements of `Λ`
  let l : ↥(Λ \ (T : Set Ω)) → Ω := fun x ↦ x
  have hl : Set.range l = Λ \ (T : Set Ω) := Subtype.range_coe
  have hΛT : Subfield.closure Λ =
      Subfield.closure (T : Set Ω) ⊔ Subfield.closure (Λ \ (T : Set Ω)) := by
    rw [← Subfield.closure_union, Set.union_sdiff_cancel hTΛ]
  have hF₀ : F₀ ⊔ Subfield.closure (Set.range l) = F' := by
    change (F ⊔ Subfield.closure (T : Set Ω)) ⊔ Subfield.closure (Set.range l) =
      F ⊔ Subfield.closure Λ
    rw [hl, hΛT, sup_assoc]
  have hE₀ : (F₀ ⊔ E) ⊔ Subfield.closure (Set.range l) = F' ⊔ E := by
    rw [← hF₀, sup_assoc, sup_comm E, ← sup_assoc]
  have hli : AlgebraicIndependent ↥(F₀ ⊔ E) l := by
    refine algebraicIndependent_interalgebraic (z := fun x : Λ ↦ (x : Ω)) hΛ
      (s := {x : Λ | (x : Ω) ∈ T}) (fun x hx ↦ ?_)
      (f := fun x : ↥(Λ \ (T : Set Ω)) ↦ (⟨x, x.2.1⟩ : Λ))
      (fun x y hxy ↦ Subtype.ext (congrArg (fun z : Λ ↦ (z : Ω)) hxy)) (fun x hx ↦ x.2.2 hx)
      (fun x ↦ ?_) fun x ↦ ?_
    · refine isAlgebraic_algebraMap (⟨x, (?_ : F₀ ⊔ E ≤ _) hx⟩ : ↥(E ⊔ Subfield.closure _))
      refine sup_le (sup_closure_le.2 ⟨hFE.trans le_sup_left, fun y hy ↦ ?_⟩) le_sup_left
      exact mem_sup_closure ⟨⟨y, hTΛ hy⟩, hy, rfl⟩
    · exact isAlgebraic_algebraMap (⟨_, mem_sup_closure rfl⟩ :
        ↥((F₀ ⊔ E) ⊔ Subfield.closure {(x : Ω)}))
    · exact isAlgebraic_algebraMap (⟨_, mem_sup_closure rfl⟩ :
        ↥((F₀ ⊔ E) ⊔ Subfield.closure {(x : Ω)}))
  -- regular forms that are defined over the smaller field
  have hreg : ∀ g ∈ F₀ ⊔ E, RegForm F' (F' ⊔ E) δ' m g → RegForm F₀ (F₀ ⊔ E) δ₀ m g := by
    intro g hg hgr
    have h1 := regForm_coeff hC₀ hfg₀ (l := l) hli (δ' := δ') (by rw [hF₀, hE₀]; exact hC')
      (P := MvPolynomial.C (⟨g, hg⟩ : ↥(F₀ ⊔ E))) (by
        rw [hF₀, hE₀, MvPolynomial.aeval_C]
        exact hgr) 0
    rwa [MvPolynomial.coeff_C, ite_eq_left rfl] at h1
  have hNT : ∀ f ∈ R', f ∈ Q → G f ∈ F₀ ⊔ E ∧ G' f ∈ F₀ ⊔ E := by
    intro f hf hfQ
    have h1 : ∀ x ∈ F' ⊔ E, N x ⊆ T → x ∈ F₀ ⊔ E := by
      intro x hx hxT
      refine (sup_closure_le.2 ⟨le_sup_right, fun y hy ↦ ?_⟩ :
        E ⊔ Subfield.closure (N x : Set Ω) ≤ _) (hNx x hx)
      exact (le_sup_left : F₀ ≤ _) (mem_sup_closure (hxT hy))
    have h2 : N (G f) ∪ N (G' f) ⊆ T := fun y hy ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, Finset.mem_filter.2 ⟨hf, hfQ⟩, hy⟩)
    exact ⟨h1 _ (hG1 f hfQ).1 (Finset.union_subset_left h2),
      h1 _ (hG2 f hfQ).1 (Finset.union_subset_right h2)⟩
  let N₀ := formField F₀ (F₀ ⊔ E) δ₀ m
  have hRN : ∀ i, F ⊔ Subfield.closure (R i : Set Ω) ≤ N₀ := by
    intro i
    refine sup_closure_le.2 ⟨hFF₀.trans le_sup_left, fun y hy ↦ ?_⟩
    have hyR : y ∈ R' := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hy⟩
    rcases hR' y hyR with h1 | h1
    · exact (le_sup_left : F₀ ≤ N₀) (mem_sup_closure
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyR, h1⟩))))
    · obtain ⟨h2, h3⟩ := hNT y hyR h1
      exact mem_sup_closure ⟨G y, G' y, hreg _ h2 (hG1 y h1), hreg _ h3 (hG2 y h1), hG0 y h1,
        hGe y h1⟩
  refine ⟨T, hTΛ, hfg₀, d, t, δ₀, hC₀, m, hm, fun x hx ↦ ?_⟩
  have h1 : ∀ a ∈ N₀ ⊔ Subfield.closure (Set.range t), IsAlgebraic N₀ a := fun a ha ↦
    isAlgebraic_sup_closure (by rintro _ ⟨i, rfl⟩; exact isAlgebraic_mono (hRN i) (hRalg i)) ha
  exact isAlgebraic_trans le_sup_left h1
    (isAlgebraic_mono (sup_le_sup_right le_sup_left _) (hC₀.alg x hx))

/-- General type descends to a smaller base field that is linearly disjoint. -/
theorem IsGeneralType.descend (hFL : F ≤ L) (hFE : F ≤ E) (h : LinDisj F E L)
    (hG : IsGeneralType L (L ⊔ E)) : IsGeneralType F E := by
  -- a transcendence basis of `L` over `F`
  obtain ⟨Λ, hΛ⟩ := (AlgebraicIndependent.matroid F Ω).exists_isBasis' (L : Set Ω)
  have hΛL : Λ ⊆ L := hΛ.subset
  have hΛi : AlgebraicIndependent F fun x : Λ ↦ (x : Ω) := hΛ.indep
  have hΛE : AlgebraicIndependent E fun x : Λ ↦ (x : Ω) :=
    (h.symm hFE hFL).algebraicIndependent (fun x ↦ hΛL x.2) hΛi
  let L₁ := F ⊔ Subfield.closure Λ
  have hL₁ : L₁ ≤ L := sup_closure_le.2 ⟨hFL, hΛL⟩
  have halg : ∀ x ∈ L, IsAlgebraic L₁ x := by
    intro x hx
    have h2 : x ∈ (AlgebraicIndependent.matroid F Ω).closure Λ := by
      rw [hΛ.closure_eq_closure]
      exact (AlgebraicIndependent.matroid F Ω).subset_closure L (Set.subset_univ _) hx
    rw [AlgebraicIndependent.matroid_closure_eq] at h2
    refine isAlgebraic_subfield (R := Algebra.adjoin F Λ) Subtype.val_injective (fun a ↦ ?_) h2
    change (a : Ω) ∈ F ⊔ Subfield.closure Λ
    rw [sup_closure_eq]
    exact (Algebra.adjoin_le_iff.2 (IntermediateField.subset_adjoin F Λ) :
      Algebra.adjoin F Λ ≤ (IntermediateField.adjoin F Λ).toSubalgebra) a.2
  have h1 : LinDisj L₁ (L₁ ⊔ E) L := h.base_right le_sup_left hL₁ hFE
  have h2 : L ⊔ E = L ⊔ (L₁ ⊔ E) := by rw [← sup_assoc, sup_eq_left.2 hL₁]
  rw [h2] at hG
  obtain ⟨T, hT, h3⟩ := (hG.descend_algebraic hL₁ halg le_sup_left h1).exists_finset hFE hΛE
  exact h3.descend_finset hFE T (hΛE.comp (fun x : T ↦ (⟨x, hT x.2⟩ : Λ))
    fun x y hxy ↦ Subtype.ext (congrArg (fun z : Λ ↦ (z : Ω)) hxy))

end Descend

end P0096
