module

public import Formalized.P0096.Specialize

/-!
# P0096: admissible extensions

The formal properties of the relation `F ⪯ₐ M` (Fact 2.3 of the paper on P0096), and the facts on
families of hypersurfaces in the form in which they are used.

## Main definitions

* `P0096.GeneralTypeFacts.AdmHyp G α κ e`: the tuple `e` satisfies the quantifier-free condition
  which says that the hypersurface with the coefficients `e` is an admissible variety.

## Main statements

* `P0096.GeneralTypeCore.Adm.trans` and `P0096.GeneralTypeCore.Adm.iSup`: transitivity and
  directed unions.
* `P0096.GeneralTypeCore.adm_of_admHyp`, `P0096.GeneralTypeCore.admHyp_of_adm`.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem LinDisj.linInd {F A L : Subfield Ω} (h : LinDisj F A L) {ι : Type*} [Finite ι] {v : ι → Ω}
    (hv : ∀ i, v i ∈ A) (hi : LinearIndependent F v) : LinearIndependent L v := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  have h1 := h n (v ∘ f.symm) (fun i ↦ hv _) (hi.comp _ f.symm.injective)
  have h2 := h1.comp f f.injective
  convert h2 using 1
  funext i
  simp

/-- A tuple that is algebraically independent over `F` stays algebraically independent over a field
that is linearly disjoint. -/
theorem LinDisj.algebraicIndependent {F A L : Subfield Ω} (h : LinDisj F A L) {σ : Type*}
    {t : σ → Ω} (ht : ∀ i, t i ∈ A) (hi : AlgebraicIndependent F t) :
    AlgebraicIndependent L t := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 : LinearIndependent F (fun m : p.support ↦ ∏ i ∈ m.1.support, t i ^ m.1 i) := by
    rw [linInd_iff]
    intro g hg hs m
    let q : MvPolynomial σ F := ∑ m : p.support, monomial m.1 (⟨g m, hg m⟩ : F)
    have hq : q = 0 := by
      refine hi.eq_zero_of_aeval_eq_zero _ ?_
      rw [← hs, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [aeval_monomial]
      rfl
    have h2 := congrArg (fun q : MvPolynomial σ F ↦ q.coeff m.1) hq
    simp only [q, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply] at h2
    rw [Finset.sum_eq_single m] at h2
    · simpa using congrArg Subtype.val h2
    · intro m' _ hm'
      rw [ite_eq_right]
      exact fun h ↦ hm' (Subtype.ext h.symm)
    · simp
  have h2 := h.linInd (fun m ↦ Subfield.prod_mem _ fun i _ ↦ Subfield.pow_mem _ (ht i) _) h1
  rw [linInd_iff] at h2
  have h3 := h2 (fun m ↦ (p.coeff m.1 : Ω)) (fun m ↦ (p.coeff m.1).2) (by
    rw [aeval_def, eval₂_eq] at hp
    rw [← hp]
    exact Finset.sum_coe_sort p.support
      (fun m ↦ ((p.coeff m : L) : Ω) * ∏ i ∈ m.support, t i ^ m i))
  by_contra h0
  obtain ⟨m, hm⟩ := Finset.ne_empty_iff_nonempty.1 (fun h ↦ h0 (support_eq_empty.1 h))
  exact (mem_support_iff.1 hm) (Subtype.ext (h3 ⟨m, hm⟩))

theorem holds_map {σ : Type} {R : Subring Ω} {g : Ω → Ω'} (hg : HomOn g (R : Set Ω))
    (hinj : ∀ x ∈ R, g x = 0 → x = 0) {e : σ → Ω} (he : ∀ j, e j ∈ R)
    (c : Finset (MvPolynomial σ ℤ) × MvPolynomial σ ℤ) :
    Holds c (fun j ↦ g (e j)) ↔ Holds c e := by
  have h1 : ∀ p : MvPolynomial σ ℤ, aeval (fun j ↦ g (e j)) p = 0 ↔ aeval e p = 0 := by
    intro p
    rw [hg.aeval_eq he]
    have h2 : aeval e p ∈ R := by
      induction p using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact intCast_mem R a
      | add p q hp hq => rw [map_add]; exact R.add_mem hp hq
      | mul_X p j hp => rw [map_mul, aeval_X]; exact R.mul_mem hp (he j)
    exact ⟨hinj _ h2, fun h ↦ by rw [h, hg.zero]⟩
  simp only [Holds, ne_eq, h1]

namespace GeneralTypeCore

section Basic

variable {G : GeneralTypeCore}

variable {F L M N : Subfield Ω}

theorem Adm.le (h : G.Adm F M) : F ≤ M := h.1

theorem Adm.of_le (h : G.Adm F N) (hF : F ≤ M) (hM : M ≤ N) : G.Adm F M :=
  ⟨hF, fun E hE hG ↦ h.2 E (hE.trans hM) hG⟩

theorem GT.le [CharZero Ω] {E : Subfield Ω} (h : G.GT F E) : F ≤ E := by
  obtain ⟨S, rfl⟩ := G.fg h
  exact le_sup_left

theorem Adm.refl (F : Subfield Ω) : G.Adm F F := ⟨le_rfl, fun _ h _ ↦ h⟩

variable [CharZero Ω]

/-- Fact 2.3(ii) of the paper. -/
theorem Adm.trans (h₁ : G.Adm F M) (h₂ : G.Adm M N) : G.Adm F N :=
  ⟨h₁.1.trans h₂.1, fun E hE hG ↦ h₁.2 E
    (le_sup_right.trans (h₂.2 (M ⊔ E) (sup_le h₂.1 hE) (G.mono h₁.1 hG))) hG⟩

/-- If `F ⪯ₐ N`, then every field `E ≥ F` inside `N` with `E` of general type over a smaller field
is equal to `F`. -/
theorem Adm.le_of_gt (h : G.Adm F N) {F₀ E : Subfield Ω} (hF : F₀ ≤ F) (hG : G.GT F₀ E)
    (hE : E ≤ N) : E ≤ F :=
  le_sup_right.trans (h.2 (F ⊔ E) (sup_le h.1 hE) (G.mono hF hG))

/-- Fact 2.3(i) of the paper: the smaller field is relatively algebraically closed. -/
theorem Adm.mem_of_isAlgebraic (h : G.Adm F M) {x : Ω} (hx : x ∈ M) (hx' : IsAlgebraic F x) :
    x ∈ F :=
  h.2 _ (sup_closure_le.2 ⟨h.1, by simpa using hx⟩)
    (G.alg F {x} (by simpa using hx')) (mem_sup_closure (by simp))

theorem Adm.map (h : G.Adm F M) (j : Ω →+* Ω') : G.Adm (F.map j) (M.map j) := by
  refine ⟨(Subfield.gc_map_comap j).monotone_l h.1, fun E hE hG ↦ ?_⟩
  have h1 : (E.comap j).map j = E := by
    rw [Subfield.map_comap_eq]
    refine inf_eq_left.2 (hE.trans ?_)
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have h2 : E.comap j ≤ M := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hE hx
    rwa [← j.injective hyx]
  rw [← h1] at hG ⊢
  exact (Subfield.gc_map_comap j).monotone_l (h.2 _ h2 ((G.map j _ _).1 hG))

/-- Fact 2.3(iv) of the paper. -/
theorem Adm.iSup {ι : Type*} [Nonempty ι] {N : ι → Subfield Ω} (hN : Directed (· ≤ ·) N)
    (h : ∀ i, G.Adm F (N i)) : G.Adm F (⨆ i, N i) := by
  classical
  refine ⟨(h (Classical.arbitrary ι)).1.trans (le_iSup N _), fun E hE hG ↦ ?_⟩
  obtain ⟨S, rfl⟩ := G.fg hG
  have h1 : ∀ T : Finset Ω, (T : Set Ω) ⊆ (⨆ i, N i : Subfield Ω) → ∃ i, (T : Set Ω) ⊆ N i := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨Classical.arbitrary ι, by simp⟩
    | insert x T _ ih =>
      intro hT
      rw [Finset.coe_insert, Set.insert_subset_iff] at hT
      obtain ⟨i, hi⟩ := ih hT.2
      obtain ⟨j, hj⟩ := (Subfield.mem_iSup_of_directed hN).1 hT.1
      obtain ⟨k, hik, hjk⟩ := hN i j
      refine ⟨k, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hjk hj, hi.trans hik⟩
  obtain ⟨i, hi⟩ := h1 S ((sup_closure_le.1 hE).2)
  exact (h i).2 _ (sup_closure_le.2 ⟨(h i).1, hi⟩) hG

end Basic

end GeneralTypeCore

/-! ### Families -/

/-- The tuple `e` satisfies the quantifier-free condition which says that the hypersurface with the
equation `hyp α κ e T W = 0` is an admissible variety. -/
def GeneralTypeFacts.AdmHyp (G : GeneralTypeFacts) {r d s : ℕ} (α : Fin s → Fin r → ℕ)
    (κ : Fin s → Fin d) (e : Fin s → Ω) : Prop :=
  ∃ c ∈ (G.family α κ).choose, Holds c e

namespace GeneralTypeCore

variable {G : GeneralTypeFacts}

section Families

variable {r d s : ℕ} {α : Fin s → Fin r → ℕ} {κ : Fin s → Fin d} {e : Fin s → Ω} {t : Fin r → Ω}
  {w : Ω}

theorem admHyp_map {A : Subfield Ω} {g : Ω → Ω'} (hg : HomOn g (A : Set Ω)) (he : ∀ j, e j ∈ A) :
    G.AdmHyp α κ (fun j ↦ g (e j)) ↔ G.AdmHyp α κ e := by
  simp only [GeneralTypeFacts.AdmHyp,
    holds_map hg.toSubring (fun x hx h ↦ (hg.eq_zero hx).1 h) (fun j ↦ he j)]

theorem admHyp_hom (j : Ω →+* Ω') : G.AdmHyp α κ (fun i ↦ j (e i)) ↔ G.AdmHyp α κ e :=
  admHyp_map (A := ⊤) (homOn_of_hom j _) (fun _ ↦ Subfield.mem_top _)

variable [CharZero Ω] {F : Subfield Ω}

theorem adm_of_admHyp (he : ∀ j, e j ∈ F) (h : G.AdmHyp α κ e) (ht : AlgebraicIndependent F t)
    (hw : hyp α κ e t w = 0) :
    GenPt F α κ e t w ∧ G.Adm F (F ⊔ Subfield.closure (insert w (Set.range t))) := by
  have := ((G.family α κ).choose_spec F e he t w ht hw).1 h
  exact ⟨⟨he, ht, hw, this.1⟩, this.2⟩

theorem admHyp_of_adm (h : GenPt F α κ e t w)
    (h' : G.Adm F (F ⊔ Subfield.closure (insert w (Set.range t)))) : G.AdmHyp α κ e :=
  ((G.family α κ).choose_spec F e h.coef t w h.ind h.root).2 ⟨h.irr, h'⟩

end Families

end GeneralTypeCore

end P0096
