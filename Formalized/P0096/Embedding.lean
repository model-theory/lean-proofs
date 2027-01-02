module

public import Formalized.P0096.Generic

/-!
# P0096: embeddings of the constants and the hypergraph into ultrapowers

An embedding of a field of constants and of a set of vertices of one structure into another one
extends to an embedding of all constants and all vertices into an ultrapower
(`P0096.IsModel.exists_embedding`). This replaces Lemma 6.1 of the paper on P0096, which uses
quantifier elimination for algebraically closed fields and for the random hypergraph, and it is also
what is needed for Lemma 5.7. The index set of the ultrapower is the set of all finite sets of
elements. For finitely many elements the embedding exists without an ultrapower: for constants by
the Nullstellensatz, for vertices by the extension property of the random hypergraph.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

namespace IsModel

variable {G : GeneralTypeFacts} {n : ℕ} {k₀ : Subfield Ω} {M : HField n Ω} {k₀' : Subfield Ω'}
  {M' : HField n Ω'} {VS : Set Ω} {v : Ω → Ω'}

/-- The embedding for finitely many vertices. -/
theorem exists_vert_finite (h : IsModel G k₀ M) (h' : IsModel G k₀' M')
    (hv : ∀ x ∈ VS, ∀ l, x ∈ M.V l → v x ∈ M'.V l) (hinj : Set.InjOn v VS)
    (hE : ∀ e, (∀ l, e l ∈ VS ∧ e l ∈ M.V l) → (e ∈ M.E ↔ (fun l ↦ v (e l)) ∈ M'.E))
    (Y : Finset Ω) (hY : (Y : Set Ω) ⊆ M.vert) :
    ∃ u : Ω → Ω', (∀ x ∈ Y, x ∈ VS → u x = v x) ∧ (∀ x ∈ Y, ∀ l, x ∈ M.V l → u x ∈ M'.V l) ∧
      Set.InjOn u Y ∧
      ∀ e, (∀ l, e l ∈ Y ∧ e l ∈ M.V l) → (e ∈ M.E ↔ (fun l ↦ u (e l)) ∈ M'.E) := by
  classical
  let Y₀ := Y.filter (· ∈ VS)
  have hY₀ : ∀ x ∈ Y₀, x ∈ VS := fun x hx ↦ (Finset.mem_filter.1 hx).2
  have key : ∀ Z : Finset Ω, (Z : Set Ω) ⊆ M.vert → (∀ x ∈ Z, x ∉ VS) →
      ∃ u : Ω → Ω', (∀ x ∈ Y₀ ∪ Z, x ∈ VS → u x = v x) ∧
      (∀ x ∈ Y₀ ∪ Z, ∀ l, x ∈ M.V l → u x ∈ M'.V l) ∧ Set.InjOn u (Y₀ ∪ Z : Finset Ω) ∧
      ∀ e, (∀ l, e l ∈ Y₀ ∪ Z ∧ e l ∈ M.V l) → (e ∈ M.E ↔ (fun l ↦ u (e l)) ∈ M'.E) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.union_empty]
      exact ⟨v, fun _ _ _ ↦ rfl, fun x hx ↦ hv x (hY₀ x hx), hinj.mono hY₀,
        fun e he ↦ hE e fun l ↦ ⟨hY₀ _ (he l).1, (he l).2⟩⟩
    | insert x Z hxZ ih =>
      intro hZ hZV
      rw [Finset.coe_insert, Set.insert_subset_iff] at hZ
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ := ih hZ.2 fun y hy ↦ hZV y (Finset.mem_insert_of_mem hy)
      obtain ⟨l, hl⟩ := hZ.1
      have hxV := hZV x (Finset.mem_insert_self x Z)
      let Y₁ := Y₀ ∪ Z
      have hxY : x ∉ Y₁ := by
        intro hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hxV (hY₀ x hx)
        · exact hxZ hx
      -- the tuples with the entry `x`
      let W : Finset (Fin n → Ω) := (Fintype.piFinset fun r ↦ if r = l then {x} else Y₁).filter
        fun e ↦ ∀ r, e r ∈ M.V r
      have hW : ∀ e ∈ W, e l = x ∧ ∀ r, r ≠ l → e r ∈ Y₁ ∧ e r ∈ M.V r := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
        rw [Fintype.mem_piFinset] at h1
        refine ⟨by simpa using h1 l, fun r hr ↦ ⟨by simpa [hr] using h1 r, h2 r⟩⟩
      obtain ⟨v₀, hv₀, hv₀Y, hS, hS'⟩ := h'.ext l
        ((W.filter (· ∈ M.E)).image fun e r ↦ u (e r))
        ((W.filter (· ∉ M.E)).image fun e r ↦ u (e r)) (Y₁.image u) (by
          intro e he r hr
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
          obtain ⟨h1, h2⟩ := (hW e₀ (Finset.mem_filter.1 he₀).1).2 r hr
          exact hu2 _ h1 r h2) (by
          intro e he r hr
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
          obtain ⟨h1, h2⟩ := (hW e₀ (Finset.mem_filter.1 he₀).1).2 r hr
          exact hu2 _ h1 r h2) (by
          intro e he e' he'
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 he'
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he₀
          obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he₁
          by_contra h5
          push Not at h5
          refine h4 ?_
          have : e₁ = e₀ := by
            funext r
            by_cases hr : r = l
            · rw [hr, (hW e₀ h1).1, (hW e₁ h3).1]
            · exact (hu3 ((hW e₀ h1).2 r hr).1 ((hW e₁ h3).2 r hr).1 (h5 r hr)).symm
          rw [this]
          exact h2)
      have hu' : ∀ y ∈ Y₁, Function.update u x v₀ y = u y := fun y hy ↦
        Function.update_of_ne (fun h1 : y = x ↦ hxY (h1 ▸ hy)) _ _
      have hux : Function.update u x v₀ x = v₀ := Function.update_self _ _ _
      have hcases : ∀ y ∈ Y₀ ∪ insert x Z, y = x ∨ y ∈ Y₁ := by
        intro y hy
        rw [Finset.union_insert] at hy
        exact Finset.mem_insert.1 hy
      have hl' : ∀ r, x ∈ M.V r → r = l := fun r hr ↦ h.disj r l x hr hl
      refine ⟨Function.update u x v₀, fun y hy hyV ↦ ?_, fun y hy r hr ↦ ?_, ?_, fun e he ↦ ?_⟩
      · rcases hcases y hy with rfl | hy
        · exact absurd hyV hxV
        · rw [hu' y hy]; exact hu1 y hy hyV
      · rcases hcases y hy with rfl | hy
        · rw [hux, hl' r hr]; exact hv₀
        · rw [hu' y hy]; exact hu2 y hy r hr
      · intro y hy y' hy' hyy
        rcases hcases y hy with h1 | h1 <;> rcases hcases y' hy' with h2 | h2
        · rw [h1, h2]
        · rw [h1, hux, hu' y' h2] at hyy
          exact absurd (hyy ▸ Finset.mem_image_of_mem u h2) hv₀Y
        · rw [h2, hux, hu' y h1] at hyy
          exact absurd (hyy ▸ Finset.mem_image_of_mem u h1) hv₀Y
        · rw [hu' y h1, hu' y' h2] at hyy
          exact hu3 h1 h2 hyy
      · by_cases hel : e l = x
        · have h1 : ∀ r, r ≠ l → e r ∈ Y₁ := by
            intro r hr
            rcases hcases _ (he r).1 with h2 | h2
            · exact absurd (hl' r (h2 ▸ (he r).2)) hr
            · exact h2
          have h2 : e ∈ W := by
            refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun r ↦ ?_, fun r ↦ (he r).2⟩
            by_cases hr : r = l
            · subst hr; simp [hel]
            · simpa [hr] using h1 r hr
          have h3 : (fun r ↦ Function.update u x v₀ (e r)) =
              Function.update (fun r ↦ u (e r)) l v₀ := by
            funext r
            by_cases hr : r = l
            · subst hr; simp [hel]
            · rw [hu' _ (h1 r hr), Function.update_of_ne hr]
          rw [h3]
          by_cases heE : e ∈ M.E
          · exact iff_of_true heE (hS _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h2, heE⟩)))
          · exact iff_of_false heE
              (hS' _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h2, heE⟩)))
        · have h1 : ∀ r, e r ∈ Y₁ := by
            intro r
            rcases hcases _ (he r).1 with h2 | h2
            · exact absurd ((hl' r (h2 ▸ (he r).2)) ▸ h2) hel
            · exact h2
          have h2 : (fun r ↦ Function.update u x v₀ (e r)) = fun r ↦ u (e r) :=
            funext fun r ↦ hu' _ (h1 r)
          rw [h2]
          exact hu4 e fun r ↦ ⟨h1 r, (he r).2⟩
  obtain ⟨u, hu⟩ := key (Y.filter (· ∉ VS)) (fun x hx ↦ hY (Finset.mem_filter.1 hx).1)
    fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hYY : Y₀ ∪ Y.filter (· ∉ VS) = Y := Finset.filter_union_filter_not_eq _ Y
  rw [hYY] at hu
  exact ⟨u, hu⟩

/-- An embedding of a field of constants and of a set of vertices extends to an embedding of all
constants and all vertices into an ultrapower. -/
theorem exists_embedding [IsAlgClosed Ω'] (h : IsModel G k₀ M) (h' : IsModel G k₀' M')
    {kS : Subfield Ω} {g : Ω → Ω'} (hg : HomOn g (kS : Set Ω)) (hgk : ∀ x ∈ kS, g x ∈ M'.k)
    (hVS : VS ⊆ M.vert) (hv : ∀ x ∈ VS, ∀ l, x ∈ M.V l → v x ∈ M'.V l) (hinj : Set.InjOn v VS)
    (hE : ∀ e, (∀ l, e l ∈ VS ∧ e l ∈ M.V l) → (e ∈ M.E ↔ (fun l ↦ v (e l)) ∈ M'.E)) :
    ∃ (ι : Type) (U : Ultrafilter ι) (g₁ v₁ : Ω → UP U Ω'),
      HomOn g₁ (M.k : Set Ω) ∧ (∀ x, g₁ x ∈ (M'.up U).k) ∧ (∀ x ∈ kS, g₁ x = cst U (g x)) ∧
      (∀ x l, x ∈ M.V l → v₁ x ∈ (M'.up U).V l) ∧ Set.InjOn v₁ M.vert ∧
      (∀ e, (∀ l, e l ∈ M.V l) → (e ∈ M.E ↔ (fun l ↦ v₁ (e l)) ∈ (M'.up U).E)) ∧
      ∀ x ∈ VS, v₁ x = cst U (v x) := by
  classical
  have : IsAlgClosed M'.k := isAlgClosed_of_closed h'.closed
  let U : Ultrafilter (Finset Ω) := Ultrafilter.of atTop
  have hU : ∀ S : Finset Ω, ∀ᶠ X in (U : Filter (Finset Ω)), S ⊆ X := fun S ↦
    (eventually_ge_atTop S).filter_mono (Ultrafilter.of_le _)
  choose f hfk hf hfg using fun X : Finset Ω ↦ exists_homOn_adjoin hg hgk X
  choose u hu1 hu2 hu3 hu4 using fun X : Finset Ω ↦
    h.exists_vert_finite h' hv hinj hE (X.filter (· ∈ M.vert))
      fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hmem : ∀ x : Ω, ∀ᶠ X in (U : Filter (Finset Ω)),
      x ∈ (Algebra.adjoin kS ((X : Finset Ω) : Set Ω) : Set Ω) := fun x ↦
    (hU {x}).mono fun X hX ↦ Algebra.subset_adjoin (hX (Finset.mem_singleton_self x))
  have hmem' : ∀ x ∈ M.vert, ∀ᶠ X in (U : Filter (Finset Ω)), x ∈ X.filter (· ∈ M.vert) :=
    fun x hx ↦ (hU {x}).mono fun X hX ↦
      Finset.mem_filter.2 ⟨hX (Finset.mem_singleton_self x), hx⟩
  refine ⟨Finset Ω, U, fun x ↦ germ U fun X ↦ f X x, fun x ↦ germ U fun X ↦ u X x,
    ⟨?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩, fun x ↦ ?_, fun x hx ↦ ?_, fun x l hx ↦ ?_,
    fun x hx y hy hxy ↦ ?_, fun e he ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← map_one (germ U)]
    exact germ_eq.2 (Eventually.of_forall fun X ↦ (hf X).one)
  · rw [← map_add]
    refine germ_eq.2 ?_
    filter_upwards [hmem x, hmem y] with X h1 h2
    exact (hf X).add x h1 y h2
  · rw [← map_mul]
    refine germ_eq.2 ?_
    filter_upwards [hmem x, hmem y] with X h1 h2
    exact (hf X).mul x h1 y h2
  · exact germ_mem_prodField.2 (Eventually.of_forall fun X ↦ hfk X x)
  · exact germ_eq.2 (Eventually.of_forall fun X ↦ hfg X x hx)
  · exact germ_mem_prodSet.2 ((hmem' x ⟨l, hx⟩).mono fun X hX ↦ hu2 X x hX l hx)
  · obtain ⟨X, h1, h2, h3⟩ := ((germ_eq.1 hxy).and ((hmem' x hx).and (hmem' y hy))).exists
    exact hu3 X h2 h3 h1
  · have h1 : ∀ᶠ X in (U : Filter (Finset Ω)), ∀ l, e l ∈ X.filter (· ∈ M.vert) :=
      eventually_forall.2 fun l ↦ hmem' (e l) ⟨l, he l⟩
    have h2 : ∀ᶠ X in (U : Filter (Finset Ω)), (e ∈ M.E ↔ (fun l ↦ u X (e l)) ∈ M'.E) :=
      h1.mono fun X hX ↦ hu4 X e fun l ↦ ⟨hX l, he l⟩
    have h3 := HField.mem_up_E (M := M') (U := U) (f := fun l X ↦ u X (e l))
    rw [h3]
    constructor
    · exact fun h4 ↦ h2.mono fun X hX ↦ hX.1 h4
    · intro h4
      obtain ⟨X, h5, h6⟩ := (h4.and h2).exists
      exact h6.2 h5
  · exact germ_eq.2 ((hmem' x (hVS hx)).mono fun X hX ↦ hu1 X x hX hx)

end IsModel

end P0096
