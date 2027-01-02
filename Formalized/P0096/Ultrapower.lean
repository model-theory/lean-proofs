module

public import Formalized.P0096.Model

/-!
# P0096: ultrapowers of fields with a coded hypergraph

The properties `P0096.IsModel` pass from a structure to its ultrapowers (`P0096.IsModel.up`). This
is the theorem of Łoś for these properties. Two of them are not first-order properties, and there
Lemma 5.2 of the paper is used: that a tuple of general type depends only on boundedly many vertices
and edges, and that there are generic points over large subfields.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

namespace HField

variable {n : ℕ} {Ω : Type} [Field Ω] {M : HField n Ω} {ι : Type} {U : Ultrafilter ι}

theorem mem_up_E {f : Fin n → ι → Ω} :
    (fun l ↦ germ U (f l)) ∈ (M.up U).E ↔ ∀ᶠ i in U, (fun l ↦ f l i) ∈ M.E := by
  constructor
  · intro h
    filter_upwards [h, rep_eventually (U := U) f] with i h1 h2
    rwa [← h2]
  · intro h
    change ∀ᶠ i in (U : Filter ι), _
    filter_upwards [h, rep_eventually (U := U) f] with i h1 h2
    rwa [h2]

theorem up_y (f : ι → Ω) : (M.up U).y (germ U f) = germ U fun i ↦ M.y (f i) :=
  germ_eq.2 ((rep_germ f).mono fun i hi ↦ by rw [hi])

theorem up_w (f : Fin n → ι → Ω) :
    (M.up U).w (fun l ↦ germ U (f l)) = germ U fun i ↦ M.w fun l ↦ f l i := star_germ _ _

theorem up_z (f : Fin n → ι → Ω) :
    (M.up U).z (fun l ↦ germ U (f l)) = germ U fun i ↦ M.z fun l ↦ f l i := star_germ _ _

theorem up_V (l : Fin n) : (M.up U).V l = prodSet U fun _ ↦ M.V l := rfl

theorem up_vert : (M.up U).vert = prodSet U fun _ ↦ M.vert := by
  ext x
  obtain ⟨f, rfl⟩ : ∃ f, germ U f = x := ⟨_, germ_rep x⟩
  simp only [vert, up_V, Set.mem_ofPred_eq, germ_mem_prodSet]
  exact eventually_exists.symm

theorem exists_germs {σ : Type*} (e : σ → UP U Ω) : ∃ f : σ → ι → Ω, (fun l ↦ germ U (f l)) = e :=
  ⟨fun l ↦ rep (e l), funext fun _ ↦ germ_rep _⟩

theorem up_gens (h : ∀ e ∈ M.E, ∀ l, e l ∈ M.V l) :
    (M.up U).gens = prodSet U fun _ ↦ M.gens := by
  have hE : ∀ e ∈ (M.up U).E, ∀ l, e l ∈ (M.up U).vert := by
    intro e he l
    obtain ⟨f, rfl⟩ := exists_germs e
    rw [up_vert, germ_mem_prodSet]
    exact (mem_up_E.1 he).mono fun i hi ↦ ⟨l, h _ hi l⟩
  ext x
  constructor
  · intro hx
    rcases mem_sub.1 hx with hx | hx | ⟨v, hv, rfl⟩ | ⟨e, he, -, rfl⟩ | ⟨e, he, -, rfl⟩
    · exact prodSet_mono (Eventually.of_forall fun i y hy ↦ mem_sub.2 (Or.inl hy)) hx
    · rw [up_vert] at hx
      exact prodSet_mono (Eventually.of_forall fun i y hy ↦ mem_sub.2 (Or.inr (Or.inl hy))) hx
    · rw [up_vert] at hv
      obtain ⟨f, hf, rfl⟩ := hv
      rw [up_y, germ_mem_prodSet]
      exact hf.mono fun i hi ↦ mem_sub.2 (Or.inr (Or.inr (Or.inl ⟨_, hi, rfl⟩)))
    · obtain ⟨f, rfl⟩ := exists_germs e
      rw [up_w, germ_mem_prodSet]
      exact (mem_up_E.1 he).mono fun i hi ↦
        mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hi, fun l ↦ ⟨l, h _ hi l⟩, rfl⟩))))
    · obtain ⟨f, rfl⟩ := exists_germs e
      rw [up_z, germ_mem_prodSet]
      exact (mem_up_E.1 he).mono fun i hi ↦
        mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hi, fun l ↦ ⟨l, h _ hi l⟩, rfl⟩))))
  · rintro ⟨f, hf, rfl⟩
    simp only [gens, mem_sub, Ultrafilter.eventually_or] at hf
    refine mem_sub.2 ?_
    rcases hf with hf | hf | hf | hf | hf
    · exact Or.inl (germ_mem_prodField.2 hf)
    · exact Or.inr (Or.inl (by rw [up_vert, germ_mem_prodSet]; exact hf))
    · have h1 : ∀ i, ∃ v, (∃ v ∈ M.vert, M.y v = f i) → v ∈ M.vert ∧ M.y v = f i := by
        intro i
        by_cases h2 : ∃ v ∈ M.vert, M.y v = f i
        · obtain ⟨v, hv⟩ := h2
          exact ⟨v, fun _ ↦ hv⟩
        · exact ⟨0, fun h3 ↦ absurd h3 h2⟩
      choose v hv using h1
      refine Or.inr (Or.inr (Or.inl ⟨germ U v, ?_, ?_⟩))
      · rw [up_vert, germ_mem_prodSet]
        exact hf.mono fun i hi ↦ (hv i hi).1
      · rw [up_y]
        exact germ_eq.2 (hf.mono fun i hi ↦ (hv i hi).2)
    · have h1 : ∀ i, ∃ e, (∃ e ∈ M.E, (∀ l, e l ∈ M.vert) ∧ M.w e = f i) →
          e ∈ M.E ∧ M.w e = f i := by
        intro i
        by_cases h2 : ∃ e ∈ M.E, (∀ l, e l ∈ M.vert) ∧ M.w e = f i
        · obtain ⟨e, he, -, hef⟩ := h2
          exact ⟨e, fun _ ↦ ⟨he, hef⟩⟩
        · exact ⟨0, fun h3 ↦ absurd h3 h2⟩
      choose e he using h1
      have he' : (fun l ↦ germ U fun i ↦ e i l) ∈ (M.up U).E :=
        mem_up_E.2 (hf.mono fun i hi ↦ (he i hi).1)
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨fun l ↦ germ U fun i ↦ e i l, he', hE _ he', ?_⟩)))
      rw [up_w]
      exact germ_eq.2 (hf.mono fun i hi ↦ (he i hi).2)
    · have h1 : ∀ i, ∃ e, (∃ e ∈ M.E, (∀ l, e l ∈ M.vert) ∧ M.z e = f i) →
          e ∈ M.E ∧ M.z e = f i := by
        intro i
        by_cases h2 : ∃ e ∈ M.E, (∀ l, e l ∈ M.vert) ∧ M.z e = f i
        · obtain ⟨e, he, -, hef⟩ := h2
          exact ⟨e, fun _ ↦ ⟨he, hef⟩⟩
        · exact ⟨0, fun h3 ↦ absurd h3 h2⟩
      choose e he using h1
      have he' : (fun l ↦ germ U fun i ↦ e i l) ∈ (M.up U).E :=
        mem_up_E.2 (hf.mono fun i hi ↦ (he i hi).1)
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨fun l ↦ germ U fun i ↦ e i l, he', hE _ he', ?_⟩)))
      rw [up_z]
      exact germ_eq.2 (hf.mono fun i hi ↦ (he i hi).2)

theorem mem_up_B (h : ∀ e ∈ M.E, ∀ l, e l ∈ M.V l) {x : UP U Ω} :
    x ∈ (M.up U).B ↔ ∃ N, x ∈ prodSet U fun _ ↦ gen N M.gens := by
  rw [B, up_gens h, mem_closure_prodSet]

theorem up_B_le (h : ∀ e ∈ M.E, ∀ l, e l ∈ M.V l) : (M.up U).B ≤ prodField U fun _ ↦ M.B := by
  rw [B, up_gens h]
  exact closure_prodSet_le _

end HField

namespace IsModel

open HField

variable {G : GeneralTypeFacts} {n : ℕ} {Ω : Type} [Field Ω] {k₀ : Subfield Ω} {M : HField n Ω}
  {ι : Type} (U : Ultrafilter ι)

theorem closed_up (h : IsModel G k₀ M) (x : UP U Ω) (hx : IsAlgebraic (M.up U).k x) :
    x ∈ (M.up U).k := by
  let q := minpoly (M.up U).k x
  have hq : q.Monic := minpoly.monic hx.isIntegral
  choose c hc hcq using fun k : Fin q.natDegree ↦
    exists_rep (F := fun _ ↦ M.k) (q.coeff k).2
  obtain ⟨y, rfl⟩ : ∃ y, germ U y = x := ⟨_, germ_rep x⟩
  have h2 : ∀ᶠ i in U, y i ^ q.natDegree + ∑ k, c k i * y i ^ (k : ℕ) = 0 := by
    have h3 := minpoly.aeval (M.up U).k (germ U y)
    change Polynomial.aeval (germ U y) q = 0 at h3
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, one_smul,
      Finset.sum_range] at h3
    refine germ_eq_zero.1 (Eq.trans ?_ h3)
    have h4 : (fun i ↦ y i ^ q.natDegree + ∑ k, c k i * y i ^ (k : ℕ)) =
        y ^ q.natDegree + ∑ k, c k * y ^ (k : ℕ) := by
      funext i
      simp
    rw [h4, map_add, map_pow, map_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hcq, map_pow]
    rfl
  exact germ_mem_prodField.2 (h2.mono fun i hi ↦
    h.closed _ (isAlgebraic_of_root (fun k ↦ hc k i) hi))

/-- Algebraic independence of finitely many vertices and edges for almost all indices. -/
theorem eventually_ind (h : IsModel G k₀ M) {σ τ : Type*} [Finite σ] [Finite τ] {v : σ → ι → Ω}
    {e : τ → Fin n → ι → Ω} (hv : ∀ j, ∀ᶠ i in U, v j i ∈ M.vert)
    (hv' : ∀ j j', j ≠ j' → ∀ᶠ i in U, v j i ≠ v j' i)
    (he : ∀ j, ∀ᶠ i in U, (fun l ↦ e j l i) ∈ M.E)
    (he' : ∀ j j', j ≠ j' → ∀ᶠ i in U, (fun l ↦ e j l i) ≠ fun l ↦ e j' l i) :
    ∀ᶠ i in U, AlgebraicIndependent M.k
      (Sum.elim (fun j ↦ v j i) (fun j ↦ M.w fun l ↦ e j l i)) := by
  have h1 : ∀ᶠ i in U, ∀ j j', j ≠ j' → v j i ≠ v j' i :=
    eventually_forall.2 fun j ↦ eventually_forall.2 fun j' ↦ by
      by_cases hj : j = j'
      · exact Eventually.of_forall fun i hj' ↦ absurd hj hj'
      · exact (hv' j j' hj).mono fun i hi _ ↦ hi
  have h2 : ∀ᶠ i in U, ∀ j j', j ≠ j' → (fun l ↦ e j l i) ≠ fun l ↦ e j' l i :=
    eventually_forall.2 fun j ↦ eventually_forall.2 fun j' ↦ by
      by_cases hj : j = j'
      · exact Eventually.of_forall fun i hj' ↦ absurd hj hj'
      · exact (he' j j' hj).mono fun i hi _ ↦ hi
  filter_upwards [eventually_forall.2 hv, h1, eventually_forall.2 he, h2] with i h3 h4 h5 h6
  have h7 := h.ind.comp (Sum.map (fun j : σ ↦ (⟨v j i, h3 j⟩ : M.vert))
    (fun j : τ ↦ (⟨fun l ↦ e j l i, h5 j⟩ : M.E))) (Function.Injective.sumMap
      (fun j j' hj ↦ by
        by_contra h8
        exact h4 j j' h8 (congrArg Subtype.val hj))
      (fun j j' hj ↦ by
        by_contra h8
        exact h6 j j' h8 (congrArg Subtype.val hj)))
  convert h7 using 1
  funext j
  rcases j with j | j <;> rfl

theorem ind_up (h : IsModel G k₀ M) : AlgebraicIndependent (M.up U).k
    (Sum.elim (fun v : (M.up U).vert ↦ (v : UP U Ω)) (fun e : (M.up U).E ↦ (M.up U).w e)) := by
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  let tV : Set (M.up U).vert := Sum.inl ⁻¹' t
  let tE : Set (M.up U).E := Sum.inr ⁻¹' t
  have : Finite tV := (ht.preimage Sum.inl_injective.injOn).to_subtype
  have : Finite tE := (ht.preimage Sum.inr_injective.injOn).to_subtype
  have h1 := h.eventually_ind U (σ := tV) (τ := tE) (v := fun j ↦ rep (j.1.1))
    (e := fun j l ↦ rep (j.1.1 l))
    (fun j ↦ mem_prodSet.1 ((Set.ext_iff.1 up_vert _).1 j.1.2)) (fun j j' hj ↦ by
      rw [Ultrafilter.eventually_not]
      intro h2
      refine hj (Subtype.ext (Subtype.ext ?_))
      rw [← germ_rep j.1.1, ← germ_rep j'.1.1]
      exact germ_eq.2 h2) (fun j ↦ j.1.2) (fun j j' hj ↦ by
      rw [Ultrafilter.eventually_not]
      intro h2
      refine hj (Subtype.ext (Subtype.ext (funext fun l ↦ ?_)))
      rw [← germ_rep (j.1.1 l), ← germ_rep (j'.1.1 l)]
      exact germ_eq.2 (h2.mono fun i hi ↦ congrFun hi l))
  have h2 := algebraicIndependent_germ (A := fun _ ↦ M.k)
    (t := Sum.elim (fun j : tV ↦ rep (j.1.1)) (fun (j : tE) i ↦ M.w fun l ↦ rep (j.1.1 l) i))
    (h1.mono fun i hi ↦ by
      convert hi using 1
      funext j
      rcases j with j | j <;> rfl)
  let q : t → tV ⊕ tE := fun s ↦ match s with
    | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, hv⟩
    | ⟨Sum.inr e, he⟩ => Sum.inr ⟨e, he⟩
  have hq : Function.Injective q := by
    rintro ⟨v | e, hv⟩ ⟨v' | e', hv'⟩ hvv
    · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj hvv)))
    · exact absurd hvv (by simp [q])
    · exact absurd hvv (by simp [q])
    · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (Sum.inr.inj hvv)))
  have h3 := h2.comp q hq
  have e : (fun s : t ↦ Sum.elim (fun v : (M.up U).vert ↦ (v : UP U Ω))
      (fun e : (M.up U).E ↦ (M.up U).w e) s.1) =
      (fun j ↦ germ U (Sum.elim (fun j : tV ↦ rep (j.1.1))
        (fun (j : tE) i ↦ M.w fun l ↦ rep (j.1.1 l) i) j)) ∘ q := by
    funext s
    rcases s with ⟨v | e, hv⟩
    · exact (germ_rep _).symm
    · rfl
  rw [e]
  exact h3

theorem ext_up (h : IsModel G k₀ M) (l : Fin n) (S S' : Finset (Fin n → UP U Ω))
    (X : Finset (UP U Ω)) (hS : ∀ e ∈ S, ∀ r, r ≠ l → e r ∈ (M.up U).V r)
    (hS' : ∀ e ∈ S', ∀ r, r ≠ l → e r ∈ (M.up U).V r)
    (hSS : ∀ e ∈ S, ∀ e' ∈ S', ∃ r, r ≠ l ∧ e r ≠ e' r) :
    ∃ v ∈ (M.up U).V l, v ∉ X ∧ (∀ e ∈ S, Function.update e l v ∈ (M.up U).E) ∧
      ∀ e ∈ S', Function.update e l v ∉ (M.up U).E := by
  classical
  have h1 : ∀ (T : Finset (Fin n → UP U Ω)), (∀ e ∈ T, ∀ r, r ≠ l → e r ∈ (M.up U).V r) →
      ∀ᶠ i in U, ∀ e ∈ T, ∀ r, r ≠ l → rep (e r) i ∈ M.V r := by
    intro T hT
    refine (Filter.eventually_all_finset T).2 fun e he ↦ eventually_forall.2 fun r ↦ ?_
    by_cases hr : r = l
    · exact Eventually.of_forall fun i hr' ↦ absurd hr hr'
    · exact (mem_prodSet.1 (hT e he r hr)).mono fun i hi _ ↦ hi
  have h2 : ∀ᶠ i in U, ∀ e ∈ S, ∀ e' ∈ S', ∃ r, r ≠ l ∧ rep (e r) i ≠ rep (e' r) i := by
    refine (Filter.eventually_all_finset S).2 fun e he ↦
      (Filter.eventually_all_finset S').2 fun e' he' ↦ ?_
    obtain ⟨r, hr, hre⟩ := hSS e he e' he'
    have h3 : ∀ᶠ i in U, rep (e r) i ≠ rep (e' r) i := by
      rw [Ultrafilter.eventually_not]
      intro h4
      refine hre ?_
      rw [← germ_rep (e r), ← germ_rep (e' r)]
      exact germ_eq.2 h4
    exact h3.mono fun i hi ↦ ⟨r, hr, hi⟩
  let P : ι → Ω → Prop := fun i v ↦ v ∈ M.V l ∧ (∀ x ∈ X, v ≠ rep x i) ∧
    (∀ e ∈ S, Function.update (fun r ↦ rep (e r) i) l v ∈ M.E) ∧
      ∀ e ∈ S', Function.update (fun r ↦ rep (e r) i) l v ∉ M.E
  have h3 : ∀ᶠ i in U, ∃ v, P i v := by
    filter_upwards [h1 S hS, h1 S' hS', h2] with i h4 h5 h6
    obtain ⟨v, hv, hvX, hvS, hvS'⟩ := h.ext l (S.image fun e r ↦ rep (e r) i)
      (S'.image fun e r ↦ rep (e r) i) (X.image fun x ↦ rep x i)
      (fun e he ↦ by obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 he; exact h4 e₁ he₁)
      (fun e he ↦ by obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 he; exact h5 e₁ he₁)
      (fun e he e' he' ↦ by
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.1 he'
        exact h6 e₁ he₁ e₂ he₂)
    exact ⟨v, hv, fun x hx hvx ↦ hvX (hvx ▸ Finset.mem_image_of_mem _ hx),
      fun e he ↦ hvS _ (Finset.mem_image_of_mem _ he),
      fun e he ↦ hvS' _ (Finset.mem_image_of_mem _ he)⟩
  have h4 : ∀ i, ∃ v, (∃ v, P i v) → P i v := fun i ↦ by
    by_cases h5 : ∃ v, P i v
    · obtain ⟨v, hv⟩ := h5
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h6 ↦ absurd h6 h5⟩
  choose v hv using h4
  have h5 : ∀ᶠ i in U, P i (v i) := h3.mono fun i hi ↦ hv i hi
  have h6 : ∀ e : Fin n → UP U Ω, Function.update e l (germ U v) =
      fun r ↦ germ U (Function.update (fun r ↦ rep (e r)) l v r) := by
    intro e
    funext r
    by_cases hr : r = l
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  have h7 : ∀ (e : Fin n → UP U Ω) i, (fun r ↦ Function.update (fun r ↦ rep (e r)) l v r i) =
      Function.update (fun r ↦ rep (e r) i) l (v i) := by
    intro e i
    funext r
    by_cases hr : r = l
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  refine ⟨germ U v, germ_mem_prodSet.2 (h5.mono fun i hi ↦ hi.1), fun hX ↦ ?_, fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · obtain ⟨i, hi, hi'⟩ := (h5.and (rep_germ v)).exists
    exact hi.2.1 _ hX hi'.symm
  · rw [h6, mem_up_E]
    exact h5.mono fun i hi ↦ by rw [h7]; exact hi.2.2.1 e he
  · rw [h6, mem_up_E, ← Ultrafilter.eventually_not]
    exact h5.mono fun i hi ↦ by rw [h7]; exact hi.2.2.2 e he

variable [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀]

theorem supp_up (h : IsModel G k₀ M) (r : ℕ) : ∃ m₀ : ℕ, ∀ a : Fin r → UP U Ω,
    (∀ j, a j ∈ (M.up U).K) →
    G.GT (k₀.map (cst U)) (k₀.map (cst U) ⊔ Subfield.closure (Set.range a)) →
    ∃ (T : Finset (UP U Ω)) (D : Finset (Fin n → UP U Ω)), (T : Set (UP U Ω)) ⊆ (M.up U).vert ∧
      (∀ e ∈ D, e ∈ (M.up U).E) ∧ (∀ e ∈ D, ∀ l, e l ∈ T) ∧ T.card ≤ m₀ ∧ D.card ≤ m₀ ∧
      ∀ j, a j ∈ (M.up U).k ⊔ Subfield.closure
        ((T : Set (UP U Ω)) ∪ (M.up U).y '' T ∪ (M.up U).w '' (D : Set (Fin n → UP U Ω)) ∪
          (M.up U).z '' (D : Set (Fin n → UP U Ω))) := by
  classical
  obtain ⟨m₀, hm₀⟩ := h.supp r
  refine ⟨m₀, fun a ha hG ↦ ?_⟩
  let P : ι → Finset Ω → Finset (Fin n → Ω) → Prop := fun i T D ↦ (T : Set Ω) ⊆ M.vert ∧
    (∀ e ∈ D, e ∈ M.E) ∧ (∀ e ∈ D, ∀ l, e l ∈ T) ∧ T.card ≤ m₀ ∧ D.card ≤ m₀ ∧
      ∀ j, rep (a j) i ∈ M.k ⊔ Subfield.closure
        ((T : Set Ω) ∪ M.y '' T ∪ M.w '' (D : Set (Fin n → Ω)) ∪ M.z '' (D : Set (Fin n → Ω)))
  have h1 : ∀ᶠ i in U, ∃ T D, P i T D := by
    have h2 : ∀ᶠ i in U, G.GT k₀ (k₀ ⊔ Subfield.closure (Set.range fun j ↦ rep (a j) i)) :=
      GeneralTypeCore.GT.eventually (a := fun j ↦ rep (a j)) (by simpa using hG)
    filter_upwards [h2, eventually_forall.2 fun j ↦ mem_prodField.1 (ha j)] with i hi hi'
    exact hm₀ _ hi' hi
  have h2 : ∀ i, ∃ T D, (∃ T D, P i T D) → P i T D := fun i ↦ by
    by_cases h3 : ∃ T D, P i T D
    · obtain ⟨T, D, hTD⟩ := h3
      exact ⟨T, D, fun _ ↦ hTD⟩
    · exact ⟨∅, ∅, fun h4 ↦ absurd h4 h3⟩
  choose T D hTD using h2
  have h3 : ∀ᶠ i in U, P i (T i) (D i) := h1.mono fun i hi ↦ hTD i hi
  -- the numbers of vertices and edges are constant
  obtain ⟨p, hp⟩ : ∃ p, ∀ᶠ i in U, (T i).card = p := by
    obtain ⟨p, hp⟩ := exists_eventually_eq (U := U)
      (fun i ↦ (⟨min (T i).card m₀, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m₀ + 1)))
    refine ⟨p, ?_⟩
    filter_upwards [hp, h3] with i hi hi'
    rw [← hi]
    exact (min_eq_left hi'.2.2.2.1).symm
  obtain ⟨q, hq⟩ : ∃ q, ∀ᶠ i in U, (D i).card = q := by
    obtain ⟨q, hq⟩ := exists_eventually_eq (U := U)
      (fun i ↦ (⟨min (D i).card m₀, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m₀ + 1)))
    refine ⟨q, ?_⟩
    filter_upwards [hq, h3] with i hi hi'
    rw [← hi]
    exact (min_eq_left hi'.2.2.2.2.1).symm
  -- enumerations
  have henum : ∀ {β : Type} [Nonempty β] (S : Finset β) (p : ℕ), ∃ f : Fin p → β, S.card = p →
      Function.Injective f ∧ ∀ x, x ∈ S ↔ ∃ c, f c = x := by
    intro β _ S p
    by_cases hS : S.card = p
    · let f := (S.equivFinOfCardEq hS).symm
      refine ⟨fun c ↦ f c, fun _ ↦ ⟨Subtype.val_injective.comp f.injective, fun x ↦
        ⟨fun hx ↦ ⟨f.symm ⟨x, hx⟩, by simp⟩, ?_⟩⟩⟩
      rintro ⟨c, rfl⟩
      exact (f c).2
    · exact ⟨fun _ ↦ Classical.arbitrary β, fun h ↦ absurd h hS⟩
  choose v hv using fun i ↦ henum (T i) p
  choose e he using fun i ↦ henum (D i) q
  have hc : ∀ (j : Fin q) (l : Fin n), ∃ c, ∀ᶠ i in U, v i c = e i j l := by
    intro j l
    refine eventually_exists.1 ?_
    filter_upwards [h3, hp, hq] with i hi hpi hqi
    exact ((hv i hpi).2 _).1 (hi.2.2.1 _ (((he i hqi).2 _).2 ⟨j, rfl⟩) l)
  choose c hc using hc
  let t : Fin p ⊕ Fin q → ι → Ω := Sum.elim (fun c i ↦ v i c) (fun j i ↦ M.w fun l ↦ e i j l)
  let y : Fin p ⊕ Fin q → ι → Ω :=
    Sum.elim (fun c i ↦ M.y (v i c)) (fun j i ↦ M.z fun l ↦ e i j l)
  have hvv : ∀ c, ∀ᶠ i in U, v i c ∈ M.vert := by
    intro c
    filter_upwards [h3, hp] with i hi hpi
    exact hi.1 (((hv i hpi).2 _).2 ⟨c, rfl⟩)
  have heE : ∀ j, ∀ᶠ i in U, e i j ∈ M.E := by
    intro j
    filter_upwards [h3, hq] with i hi hqi
    exact hi.2.1 _ (((he i hqi).2 _).2 ⟨j, rfl⟩)
  have ht : ∀ᶠ i in U, AlgebraicIndependent M.k (fun s ↦ t s i) := by
    have h4 := h.eventually_ind U (v := fun c i ↦ v i c) (e := fun j l i ↦ e i j l) hvv
      (fun c c' hcc ↦ hp.mono fun i hi h5 ↦ hcc ((hv i hi).1 h5)) heE
      (fun j j' hjj ↦ hq.mono fun i hi h5 ↦ hjj ((he i hi).1 h5))
    refine h4.mono fun i hi ↦ ?_
    convert hi using 1
    funext s
    rcases s with s | s <;> rfl
  have htm : ∀ s, germ U (t s) ∈
      (M.up U).k ⊔ Subfield.closure (Set.range fun s ↦ germ U (t s)) := fun s ↦
    mem_sup_closure ⟨s, rfl⟩
  have hy : ∀ s, IsAlgebraic
      ↥((M.up U).k ⊔ Subfield.closure (Set.range fun s ↦ germ U (t s))) (germ U (y s)) := by
    intro s
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rcases s with c | j
    · have h4 : germ U (y (Sum.inl c)) ^ 2 = germ U (t (Sum.inl c)) ^ 5 - 1 := by
        rw [← map_pow, ← map_pow, ← map_one (germ U), ← map_sub]
        exact germ_eq.2 ((hvv c).mono fun i hi ↦ h.y_sq _ hi)
      rw [h4]
      exact isAlgebraic_algebraMap (⟨_, Subfield.sub_mem _ (Subfield.pow_mem _ (htm _) 5)
        (Subfield.one_mem _)⟩ : ↥((M.up U).k ⊔ Subfield.closure (Set.range fun s ↦ germ U (t s))))
    · have h4 : germ U (y (Sum.inr j)) ^ 2 =
          (∏ l, germ U (t (Sum.inl (c j l)))) ^ 5 * germ U (t (Sum.inr j)) ^ 10 - 1 := by
        rw [← map_prod, ← map_pow, ← map_pow, ← map_pow, ← map_one (germ U), ← map_mul, ← map_sub]
        refine germ_eq.2 ?_
        filter_upwards [heE j, eventually_forall.2 (hc j)] with i hi hi'
        have h5 := h.z_sq _ hi
        simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Finset.prod_apply, Pi.one_apply]
        change M.z _ ^ 2 = (∏ l, v i (c j l)) ^ 5 * M.w _ ^ 10 - 1
        rw [h5]
        simp only [hi']
      rw [h4]
      exact isAlgebraic_algebraMap (⟨_, Subfield.sub_mem _ (Subfield.mul_mem _
        (Subfield.pow_mem _ (Subfield.prod_mem _ fun l _ ↦ htm _) 5)
        (Subfield.pow_mem _ (htm _) 10)) (Subfield.one_mem _)⟩ :
          ↥((M.up U).k ⊔ Subfield.closure (Set.range fun s ↦ germ U (t s))))
  have hadm := GeneralTypeCore.adm_prod_tuple (G := G.toGeneralTypeCrit) (k₀ := k₀) (U := U)
    (A := fun _ ↦ M.k) (Eventually.of_forall fun _ ↦ h.k₀_le) ht hy
  have hk₀ : k₀.map (cst U) ≤ (M.up U).k := map_cst_le fun x hx ↦
    Eventually.of_forall fun _ ↦ h.k₀_le hx
  have h5 := hadm.le_of_gt (hk₀.trans le_sup_left) hG (sup_closure_le.2
    ⟨(hk₀.trans le_sup_left).trans hadm.1, by
      rintro _ ⟨j, rfl⟩
      refine mem_prodField.2 ?_
      filter_upwards [h3, hp, hq] with i hi hpi hqi
      refine (sup_le_sup_left (Subfield.closure_mono ?_) _) (hi.2.2.2.2.2 j)
      rintro _ (((hx | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · obtain ⟨c, rfl⟩ := ((hv i hpi).2 _).1 hx
        exact Or.inr ⟨Sum.inl c, rfl⟩
      · obtain ⟨c, rfl⟩ := ((hv i hpi).2 _).1 hx
        exact Or.inl ⟨Sum.inl c, rfl⟩
      · obtain ⟨j, rfl⟩ := ((he i hqi).2 _).1 hx
        exact Or.inr ⟨Sum.inr j, rfl⟩
      · obtain ⟨j, rfl⟩ := ((he i hqi).2 _).1 hx
        exact Or.inl ⟨Sum.inr j, rfl⟩⟩)
  refine ⟨Finset.univ.image fun c ↦ germ U fun i ↦ v i c,
    Finset.univ.image fun j l ↦ germ U fun i ↦ e i j l, ?_, ?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    rw [up_vert]
    exact germ_mem_prodSet.2 (hvv c)
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact mem_up_E.2 (heE j)
  · intro x hx l
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨c j l, Finset.mem_univ _, germ_eq.2 (hc j l)⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi, hi'⟩ := (h3.and hp).exists
    rw [← hi']
    exact hi.2.2.2.1
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi, hi'⟩ := (h3.and hq).exists
    rw [← hi']
    exact hi.2.2.2.2.1
  · refine (sup_le_sup_left (Subfield.closure_mono ?_) _) (h5 (mem_sup_closure ⟨j, rfl⟩))
    rintro _ (⟨c | j, rfl⟩ | ⟨c | j, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), up_y _⟩))
    · exact Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), up_z _⟩
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
    · exact Or.inl (Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), up_w _⟩)

theorem rich_up (h : IsModel G k₀ M) (X : Finset (UP U Ω))
    (hX : (X : Set (UP U Ω)) ⊆ (M.up U).K) {r d s : ℕ} (α : Fin s → Fin r → ℕ)
    (κ : Fin s → Fin d) (e : Fin s → UP U Ω) (hd : 0 < d) (he : ∀ j, e j ∈ (M.up U).K)
    (hA : G.AdmHyp α κ e) :
    ∃ (F : Subfield (UP U Ω)) (t : Fin r → UP U Ω) (w : UP U Ω), (M.up U).B ≤ F ∧
      (X : Set (UP U Ω)) ⊆ F ∧ (∀ j, e j ∈ F) ∧ F ≤ (M.up U).K ∧ (∀ i, t i ∈ (M.up U).K) ∧
      w ∈ (M.up U).K ∧ AlgebraicIndependent F t ∧ hyp α κ e t w = 0 ∧
      G.Adm (F ⊔ Subfield.closure (insert w (Set.range t))) (M.up U).K := by
  classical
  let P : ι → Subfield Ω → (Fin r → Ω) → Ω → Prop := fun i F t w ↦ M.B ≤ F ∧
    (∀ x ∈ X, rep x i ∈ F) ∧ (∀ j, rep (e j) i ∈ F) ∧ F ≤ M.K ∧ (∀ j, t j ∈ M.K) ∧ w ∈ M.K ∧
    AlgebraicIndependent F t ∧ hyp α κ (fun j ↦ rep (e j) i) t w = 0 ∧
      G.Adm (F ⊔ Subfield.closure (insert w (Set.range t))) M.K
  have h1 : ∀ᶠ i in U, ∃ F t w, P i F t w := by
    have h2 : ∀ᶠ i in U, G.AdmHyp α κ (fun j ↦ rep (e j) i) :=
      admHyp_germ.1 (by simpa using hA)
    have h3 : ∀ᶠ i in U, ∀ x ∈ X, rep x i ∈ M.K :=
      (Filter.eventually_all_finset X).2 fun x hx ↦ mem_prodField.1 (hX hx)
    filter_upwards [h2, eventually_forall.2 fun j ↦ mem_prodField.1 (he j), h3] with i hi hi' hi''
    obtain ⟨F, t, w, h4, h5, h6⟩ := h.rich (X.image fun x ↦ rep x i) (by
      intro x hx
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hx
      exact hi'' x₁ hx₁) α κ _ hd hi' hi
    exact ⟨F, t, w, h4, fun x hx ↦ h5 (Finset.mem_image_of_mem _ hx), h6⟩
  have h2 : ∀ i, ∃ F t w, (∃ F t w, P i F t w) → P i F t w := fun i ↦ by
    by_cases h3 : ∃ F t w, P i F t w
    · obtain ⟨F, t, w, hP⟩ := h3
      exact ⟨F, t, w, fun _ ↦ hP⟩
    · exact ⟨⊥, 0, 0, fun h4 ↦ absurd h4 h3⟩
  choose F t w hP using h2
  have h3 : ∀ᶠ i in U, P i (F i) (t i) (w i) := h1.mono fun i hi ↦ hP i hi
  have he' : ∀ j, e j ∈ prodField U F := fun j ↦ mem_prodField.2 (h3.mono fun i hi ↦ hi.2.2.1 j)
  have h0 : hyp α κ e (fun j ↦ germ U fun i ↦ t i j) (germ U w) = 0 := by
    have h4 := hyp_germ (U := U) α κ (fun j ↦ rep (e j)) (fun j i ↦ t i j) w
    simp only [germ_rep] at h4
    rw [h4]
    exact germ_eq_zero.2 (h3.mono fun i hi ↦ hi.2.2.2.2.2.2.2.1)
  have hkF : ∀ᶠ i in U, k₀ ≤ F i := h3.mono fun i hi ↦ (h.k₀_le.trans (k_le_B M)).trans hi.1
  refine ⟨prodField U F, fun j ↦ germ U fun i ↦ t i j, germ U w, ?_, ?_, he', ?_, fun j ↦ ?_, ?_,
    algebraicIndependent_germ (h3.mono fun i hi ↦ hi.2.2.2.2.2.2.1), h0, ?_⟩
  · exact (up_B_le h.edge).trans (prodField_mono (h3.mono fun i hi ↦ hi.1))
  · exact fun x hx ↦ mem_prodField.2 (h3.mono fun i hi ↦ hi.2.1 x hx)
  · exact prodField_mono (h3.mono fun i hi ↦ hi.2.2.2.1)
  · exact germ_mem_prodField.2 (h3.mono fun i hi ↦ hi.2.2.2.2.1 j)
  · exact germ_mem_prodField.2 (h3.mono fun i hi ↦ hi.2.2.2.2.2.1)
  · have h4 := GeneralTypeCore.adm_prod_hyp (G := G.toGeneralTypeCrit) hkF he'
      (t := fun j i ↦ t i j) (h3.mono fun i hi ↦ hi.2.2.2.2.2.2.1) h0
    exact h4.trans (GeneralTypeCore.Adm.prod (k₀ := k₀)
      (hkF.mono fun i hi ↦ hi.trans le_sup_left) (h3.mono fun i hi ↦ hi.2.2.2.2.2.2.2.2))

/-- The properties pass to ultrapowers. -/
theorem up (h : IsModel G k₀ M) : IsModel G (k₀.map (cst U)) (M.up U) where
  k₀_le := map_cst_le fun _ hx ↦ Eventually.of_forall fun _ ↦ h.k₀_le hx
  k_le := prodField_mono (Eventually.of_forall fun _ ↦ h.k_le)
  closed := h.closed_up U
  vert_mem v hv := by
    rw [up_vert] at hv
    exact prodSet_mono (Eventually.of_forall fun _ ↦ h.vert_mem) hv
  y_mem v hv := by
    rw [up_vert] at hv
    obtain ⟨f, hf, rfl⟩ := hv
    rw [up_y]
    exact germ_mem_prodField.2 (hf.mono fun i hi ↦ h.y_mem _ hi)
  y_sq v hv := by
    rw [up_vert] at hv
    obtain ⟨f, hf, rfl⟩ := hv
    rw [up_y, ← map_pow, ← map_pow, ← map_one (germ U), ← map_sub]
    exact germ_eq.2 (hf.mono fun i hi ↦ h.y_sq _ hi)
  edge e he l := by
    obtain ⟨f, rfl⟩ := exists_germs e
    exact germ_mem_prodSet.2 ((mem_up_E.1 he).mono fun i hi ↦ h.edge _ hi l)
  w_mem e he := by
    obtain ⟨f, rfl⟩ := exists_germs e
    rw [up_w]
    exact germ_mem_prodField.2 ((mem_up_E.1 he).mono fun i hi ↦ h.w_mem _ hi)
  z_mem e he := by
    obtain ⟨f, rfl⟩ := exists_germs e
    rw [up_z]
    exact germ_mem_prodField.2 ((mem_up_E.1 he).mono fun i hi ↦ h.z_mem _ hi)
  z_sq e he := by
    obtain ⟨f, rfl⟩ := exists_germs e
    rw [up_z, up_w, ← map_prod, ← map_pow, ← map_pow, ← map_pow, ← map_one (germ U), ← map_mul,
      ← map_sub]
    refine germ_eq.2 ((mem_up_E.1 he).mono fun i hi ↦ ?_)
    have := h.z_sq _ hi
    simpa using this
  disj l l' v hv hv' := by
    obtain ⟨f, rfl⟩ : ∃ f, germ U f = v := ⟨_, germ_rep v⟩
    obtain ⟨i, hi, hi'⟩ := ((germ_mem_prodSet.1 hv).and (germ_mem_prodSet.1 hv')).exists
    exact h.disj l l' _ hi hi'
  ind := h.ind_up U
  ext := h.ext_up U
  supp := h.supp_up U
  rich X hX _ _ _ α κ e hd he hA := h.rich_up U X hX α κ e hd he hA

end IsModel

end P0096
