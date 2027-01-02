module

public import Formalized.P0096.GeneralType.CurveGerms
public import Formalized.P0096.GeneralType.Mono

/-!
# P0096: germs of the coefficients of regular forms

Let `K i = F i (t i, w i)` be the function fields of hypersurfaces of a family, and let `E i` be a
subfield of `K i` with a transcendence basis `s i` over `F i`. Suppose that the pluricanonical forms
with the coefficients `g i` and `g i * s i l` with respect to `s i` are regular on `E i`. Then the
germs of `s` and `g` belong to the function field `F(t, w)` of the germ. In other words, these
elements are rational functions of `(t i, w i)` of bounded degree.

For the proof, all but one of the coordinates `t i j` are added to the base field. If `E i` is not
algebraic over the resulting field, then a part of these coordinates can be chosen over which `s i`
is a transcendence basis of `K i`. The form is regular on `K i` over this part, and then it gives a
regular form on the curve with the coordinate `t i j`.

## Main statements

* `P0096.RegForm.generic_fibre_iter`: the restriction of a regular form to a curve.
* `P0096.exists_coords`: the choice of coordinates.
* `P0096.germ_form_mem`.
-/

@[expose] public section

namespace P0096

open Filter

variable {Ω : Type} [Field Ω]

/-- A derivation that maps a subfield into a larger field maps all elements of the larger field that
are algebraic over the subfield into the larger field. -/
theorem IsDer.maps_of_isAlgebraic [CharZero Ω] {F E K L : Subfield Ω} {δ : Ω → Ω}
    (h : IsDer F E δ) (hKL : K ≤ L) (hL : L ≤ E) (hK : ∀ x ∈ K, δ x ∈ L) {x : Ω} (hx : x ∈ L)
    (hxK : IsAlgebraic K x) : δ x ∈ L := by
  have hint : IsIntegral K x := hxK.isIntegral
  let p : Polynomial Ω := (minpoly K x).map K.subtype
  have hpK : ∀ k, p.coeff k ∈ K := fun k ↦ by
    rw [Polynomial.coeff_map]
    exact ((minpoly K x).coeff k).2
  have h1 : p.eval x = 0 := by
    rw [Polynomial.eval_map]
    exact minpoly.aeval K x
  have h2 : p.derivative.eval x ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    have h3 := (minpoly.irreducible hint).separable
    exact fun h4 ↦ h3.aeval_derivative_ne_zero (minpoly.aeval K x) h4
  have h3 := h.polynomial_eval (hL hx) fun k ↦ hL (hKL (hpK k))
  rw [h1, h.zero] at h3
  have h4 : p.derivative.eval x ∈ L := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine L.sum_mem fun k _ ↦ L.mul_mem ?_ (L.pow_mem hx k)
    rw [Polynomial.coeff_derivative]
    exact L.mul_mem (hKL (hpK _)) (L.add_mem (natCast_mem _ _) L.one_mem)
  have h5 : δ x = -(∑ k ∈ p.support, δ (p.coeff k) * x ^ k) * (p.derivative.eval x)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ h2]
    linear_combination -h3
  rw [h5]
  exact L.mul_mem (L.neg_mem (L.sum_mem fun k _ ↦ L.mul_mem (hK _ (hpK k)) (L.pow_mem hx k)))
    (L.inv_mem h4)

/-! ### Restriction to curves -/

/-- The restriction of a regular form to the generic fibre over all but the last coordinate. -/
theorem RegForm.generic_fibre_iter [CharZero Ω] {K : Subfield Ω} {n : ℕ} : ∀ {M : Subfield Ω}
    {b : Fin n → Ω} {τ : Ω} {D : Fin (n + 1) → Ω → Ω},
    Coord M K (Fin.snoc b τ : Fin (n + 1) → Ω) D →
    (∃ S : Finset Ω, K = M ⊔ Subfield.closure S) →
    ∃ D', Coord (M ⊔ Subfield.closure (Set.range b)) K (fun _ : Fin 1 ↦ τ) D' ∧
      ∀ {m : ℕ} {g : Ω}, RegForm M K D m g →
        RegForm (M ⊔ Subfield.closure (Set.range b)) K D' m g := by
  induction n with
  | zero =>
    intro M b τ D hC _
    have h1 : M ⊔ Subfield.closure (Set.range b) = M := by simp
    have h2 : (Fin.snoc b τ : Fin 1 → Ω) = fun _ ↦ τ := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact Fin.snoc_last (α := fun _ ↦ Ω) τ b
    rw [h2] at hC
    rw [h1]
    exact ⟨D, hC, fun hg ↦ hg⟩
  | succ n ih =>
    intro M b τ D hC hfg
    obtain ⟨b₀, b', rfl⟩ : ∃ b₀ b', b = Fin.cons b₀ b' :=
      ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    rw [← Fin.cons_snoc_eq_snoc_cons] at hC
    let x : Fin (n + 1) → Ω := Fin.snoc b' τ
    have hb₀ : b₀ ∈ K := by simpa using hC.mem 0
    have hxK : ∀ i, x i ∈ K := fun i ↦ by simpa using hC.mem i.succ
    have hMK : M ⊔ Subfield.closure {b₀} ≤ K :=
      sup_closure_le.2 ⟨hC.le, Set.singleton_subset_iff.2 hb₀⟩
    have hind := hC.algebraicIndependent
    have hxi : AlgebraicIndependent ↥(M ⊔ Subfield.closure {b₀}) x := by
      have h1 : Transcendental ↥(M ⊔ Subfield.closure (Set.range x)) b₀ := by
        have h2 := transcendental_of_algebraicIndependent hind (s := {0}ᶜ) (j := 0) fun h ↦ h rfl
        have h3 : (Fin.cons b₀ x : Fin (n + 2) → Ω) '' {0}ᶜ = Set.range x := by
          ext z
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
            exact ⟨i, by simp⟩
          · rintro ⟨i, rfl⟩
            exact ⟨i.succ, Fin.succ_ne_zero i, by simp⟩
        rw [h3] at h2
        simpa using h2
      refine algebraicIndependent_sup (M := M ⊔ Subfield.closure (Set.range x)) le_sup_left
        (fun i ↦ mem_sup_closure (Set.mem_range_self i)) ?_ ?_
      · exact hind.comp Fin.succ (Fin.succ_injective _)
      · exact algebraicIndependent_unique_type_iff.2 h1
    have halg : ∀ z ∈ K, IsAlgebraic ↥((M ⊔ Subfield.closure {b₀}) ⊔
        Subfield.closure (Set.range x)) z := fun z hz ↦ by
      refine isAlgebraic_mono ?_ (hC.alg z hz)
      refine sup_closure_le.2 ⟨le_sup_left.trans le_sup_left, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact (le_sup_left : M ⊔ Subfield.closure {b₀} ≤ _) (mem_sup_closure (by simp))
      · exact mem_sup_closure ⟨i, by simp [x]⟩
    obtain ⟨δ', hC'⟩ := exists_coord hMK hxK hxi halg
    have hfg' : ∃ S : Finset Ω, K = (M ⊔ Subfield.closure {b₀}) ⊔ Subfield.closure S := by
      obtain ⟨S, hS⟩ := hfg
      refine ⟨S, le_antisymm ?_ (sup_le hMK ?_)⟩
      · conv_lhs => rw [hS]
        exact sup_le_sup_right le_sup_left _
      · conv_rhs => rw [hS]
        exact le_sup_right
    obtain ⟨D', hD', hreg⟩ := ih hC' hfg'
    have h1 : (M ⊔ Subfield.closure {b₀}) ⊔ Subfield.closure (Set.range b') =
        M ⊔ Subfield.closure (Set.range (Fin.cons b₀ b' : Fin (n + 1) → Ω)) := by
      rw [sup_assoc, ← Subfield.closure_union, Fin.range_cons]
      rfl
    rw [h1] at hD' hreg
    exact ⟨D', hD', fun hg ↦ hreg (hg.generic_fibre rfl hC hC' hfg)⟩

/-! ### Choice of coordinates -/

/-- If `E` is not algebraic over the field that is generated by all coordinates except `t j`, then
some of these coordinates, with indices in `S`, generate a field over which a given transcendence
basis `s` of `E` is a transcendence basis of `F(t, w)`. Another transcendence basis over this field
consists of the other coordinates, the last one being `t j`. -/
theorem exists_coords [CharZero Ω] {F E : Subfield Ω} {r d a : ℕ} {α : Fin a → Fin r → ℕ}
    {κ : Fin a → Fin d} {e : Fin a → Ω} {t : Fin r → Ω} {w : Ω} (h : GenPt F α κ e t w)
    (hE : E ≤ F ⊔ Subfield.closure (insert w (Set.range t))) {n : ℕ} {s : Fin (n + 1) → Ω}
    {D : Fin (n + 1) → Ω → Ω} (hC : Coord F E s D) {j : Fin r} {x : Ω} (hx : x ∈ E)
    (hxt : ¬ IsAlgebraic (coordSub F t j) x) :
    ∃ (S : Finset (Fin r)) (β : Fin n → Fin r), (S : Set (Fin r)) ∪ Set.range β = {j}ᶜ ∧
      (∃ D', Coord (F ⊔ Subfield.closure (t '' S))
        (F ⊔ Subfield.closure (insert w (Set.range t))) s D') ∧
      ∃ D', Coord (F ⊔ Subfield.closure (t '' S))
        (F ⊔ Subfield.closure (insert w (Set.range t))) (Fin.snoc (t ∘ β) (t j) :
          Fin (n + 1) → Ω) D' := by
  classical
  let K := F ⊔ Subfield.closure (insert w (Set.range t))
  let B := coordSub F t j
  have htK : ∀ l, t l ∈ K := fun l ↦
    mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self l))
  have hFK : F ≤ K := le_sup_left
  have hsK : ∀ i, s i ∈ K := fun i ↦ hE (hC.mem i)
  -- `K` is algebraic over `B(s)`
  have h1 : ∀ z ∈ K, IsAlgebraic ↥(B ⊔ Subfield.closure (Set.range s)) z := by
    obtain ⟨i, hi⟩ : ∃ i, Transcendental B (s i) := by
      by_contra hcon
      have hcon' : ∀ i, IsAlgebraic B (s i) := fun i ↦ not_not.1 fun hi ↦ hcon ⟨i, hi⟩
      refine hxt (isAlgebraic_trans (F := B) (L := B ⊔ Subfield.closure (Set.range s)) le_sup_left
        (fun z hz ↦ isAlgebraic_sup_closure ?_ hz) ?_)
      · rintro _ ⟨i, rfl⟩
        exact hcon' i
      · exact isAlgebraic_mono (sup_le_sup_right (le_coordSub F t j) _) (hC.alg x hx)
    have h2 : ∀ z ∈ K, IsAlgebraic ↥(B ⊔ Subfield.closure (Set.range fun _ : Fin 1 ↦ t j)) z := by
      intro z hz
      have h3 := isAlgebraic_of_hyp h.coef h.root hz
      rw [Set.range_const, coordSub_sup]
      exact h3
    intro z hz
    have h3 := isAlgebraic_of_independent (F := B) (s := fun _ : Fin 1 ↦ t j)
      (w := fun _ : Fin 1 ↦ s i) (algebraicIndependent_unique_type_iff.2 hi)
      (fun _ ↦ h2 _ (hsK i)) (h2 z hz)
    refine isAlgebraic_mono (sup_le_sup_left (Subfield.closure_mono ?_) _) h3
    rintro _ ⟨_, rfl⟩
    exact ⟨i, rfl⟩
  -- the indices
  obtain ⟨T, hT, hTi, hTalg⟩ := exists_algebraicIndependent_subset
    (F ⊔ Subfield.closure (Set.range s)) ((Finset.univ.erase j).image t)
  let S : Finset (Fin r) := (Finset.univ.erase j).filter fun l ↦ t l ∈ T
  have hST : t '' S = T := by
    ext z
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact (Finset.mem_filter.1 hl).2
    · intro hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hT hz)
      exact ⟨l, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl, hz⟩), rfl⟩
  let M := F ⊔ Subfield.closure (t '' S)
  have hMK : M ≤ K := sup_closure_le.2 ⟨hFK, by rintro _ ⟨l, -, rfl⟩; exact htK l⟩
  have hsi : AlgebraicIndependent M s := by
    have h2 := algebraicIndependent_sup (F := F) (M := F ⊔ Subfield.closure (Set.range s))
      le_sup_left (fun i ↦ mem_sup_closure (Set.mem_range_self i)) hC.algebraicIndependent hTi
    rwa [← hST] at h2
  have hsalg : ∀ z ∈ K, IsAlgebraic ↥(M ⊔ Subfield.closure (Set.range s)) z := by
    intro z hz
    let L := M ⊔ Subfield.closure (Set.range s)
    have hFL : F ⊔ Subfield.closure (Set.range s) ≤ L := sup_le_sup_right le_sup_left _
    refine isAlgebraic_trans (L := L ⊔ Subfield.closure (t '' {j}ᶜ)) le_sup_left
      (fun y hy ↦ isAlgebraic_sup_closure ?_ hy) (isAlgebraic_mono ?_ (h1 z hz))
    · rintro _ ⟨l, hl, rfl⟩
      refine isAlgebraic_mono ?_ (hTalg (t l) (Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)))
      refine sup_closure_le.2 ⟨hFL, fun y hy ↦ ?_⟩
      exact (le_sup_left : M ≤ L) (mem_sup_closure (hST.symm ▸ hy))
    · refine sup_le (sup_closure_le.2 ⟨(le_sup_left.trans hFL).trans le_sup_left, ?_⟩)
        (le_sup_right.trans le_sup_left)
      exact fun y hy ↦ mem_sup_closure hy
  obtain ⟨D₁, hD₁⟩ := exists_coord hMK hsK hsi hsalg
  -- the other coordinates
  let R : Finset (Fin r) := (Finset.univ.erase j) \ S
  let β : Fin R.card → Fin r := fun i ↦ R.equivFin.symm i
  have hβ : Set.range β = R := by
    ext l
    constructor
    · rintro ⟨i, rfl⟩
      exact (R.equivFin.symm i).2
    · intro hl
      exact ⟨R.equivFin ⟨l, hl⟩, by simp [β]⟩
  have hβi : Function.Injective β := fun i i' hii ↦ R.equivFin.symm.injective (Subtype.ext hii)
  have hjR : j ∉ R := fun hj ↦ (Finset.mem_erase.1 (Finset.mem_sdiff.1 hj).1).1 rfl
  have hjS : j ∉ S := fun hj ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 hj).1).1 rfl
  have hSR : (S : Set (Fin r)) ∪ Set.range β = {j}ᶜ := by
    rw [hβ]
    ext l
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hl | hl)
      · exact fun h2 ↦ hjS (h2 ▸ hl)
      · exact fun h2 ↦ hjR (h2 ▸ hl)
    · intro hl
      by_cases hlS : l ∈ S
      · exact Or.inl hlS
      · exact Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩, hlS⟩)
  let γ : Fin (R.card + 1) → Fin r := Fin.snoc β j
  have hγ : (Fin.snoc (t ∘ β) (t j) : Fin (R.card + 1) → Ω) = t ∘ γ := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [γ]
  have hγi : Function.Injective γ := by
    refine Fin.snoc_injective_iff.2 ⟨hβi, fun hj ↦ hjR ?_⟩
    rw [hβ] at hj
    exact hj
  have hγS : ∀ i, γ i ∉ S := by
    intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa [γ] using hjS
    · have h2 : β i ∈ R := by
        have h3 : β i ∈ (R : Set (Fin r)) := hβ ▸ Set.mem_range_self i
        exact h3
      simpa [γ] using (Finset.mem_sdiff.1 h2).2
  have hγind : AlgebraicIndependent M (t ∘ γ) :=
    algebraicIndependent_interalgebraic (z := t) h.ind (s := (S : Set (Fin r)))
      (fun x hx ↦ isAlgebraic_algebraMap (⟨x, hx⟩ : M)) (f := γ) hγi hγS
      (fun i ↦ isAlgebraic_algebraMap (⟨_, mem_sup_closure rfl⟩ :
        ↥(M ⊔ Subfield.closure {t (γ i)})))
      fun i ↦ isAlgebraic_algebraMap (⟨_, mem_sup_closure rfl⟩ :
        ↥(M ⊔ Subfield.closure {(t ∘ γ) i}))
  have hγalg : ∀ z ∈ K, IsAlgebraic ↥(M ⊔ Subfield.closure (Set.range (t ∘ γ))) z := by
    intro z hz
    refine isAlgebraic_mono ?_ (isAlgebraic_of_hyp h.coef h.root hz)
    refine sup_closure_le.2 ⟨le_sup_left.trans le_sup_left, ?_⟩
    rintro _ ⟨l, rfl⟩
    by_cases hlj : l = j
    · refine mem_sup_closure ⟨Fin.last _, ?_⟩
      simp [γ, hlj]
    · have h2 : l ∈ (S : Set (Fin r)) ∪ Set.range β := hSR ▸ hlj
      rcases h2 with h2 | ⟨i, rfl⟩
      · exact (le_sup_left : M ≤ _) (mem_sup_closure ⟨l, h2, rfl⟩)
      · refine mem_sup_closure ⟨i.castSucc, ?_⟩
        simp [γ]
  obtain ⟨D₂, hD₂⟩ := exists_coord (t := t ∘ γ) hMK (fun i ↦ htK (γ i)) hγind hγalg
  rw [← hγ] at hD₂
  have hcard : n + 1 = R.card + 1 := hD₁.card_eq hD₂
  obtain rfl : n = R.card := by omega
  exact ⟨S, β, hSR, ⟨D₁, hD₁⟩, D₂, hD₂⟩

/-! ### Germs of Jacobian determinants -/

section Germ

variable {ι : Type} {U : Ultrafilter ι}

/-- Derivations of almost all fields give a derivation of the ultraproduct. -/
theorem isDer_germ {F E : ι → Subfield Ω} {D : ι → Ω → Ω} (h : ∀ᶠ i in U, IsDer (F i) (E i) (D i)) :
    IsDer (prodField U F) (prodField U E) fun x ↦ germ U fun i ↦ D i (rep x i) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← map_add]
    refine germ_eq.2 ?_
    have h1 : ∀ᶠ i in U, rep (x + y) i = rep x i + rep y i := by
      have h2 := rep_germ (U := U) (rep x + rep y)
      rw [map_add, germ_rep, germ_rep] at h2
      exact h2
    filter_upwards [h, h1, mem_prodField.1 hx, mem_prodField.1 hy] with i h2 h3 h4 h5
    rw [h3, h2.add _ h4 _ h5]
    rfl
  · have h1 : ∀ᶠ i in U, rep (x * y) i = rep x i * rep y i := by
      have h2 := rep_germ (U := U) (rep x * rep y)
      rw [map_mul, germ_rep, germ_rep] at h2
      exact h2
    conv_rhs => rw [← germ_rep x, ← germ_rep y]
    rw [← map_mul, ← map_mul, ← map_add]
    refine germ_eq.2 ?_
    have h3 := rep_germ (U := U) (rep x)
    have h4 := rep_germ (U := U) (rep y)
    filter_upwards [h, h1, mem_prodField.1 hx, mem_prodField.1 hy, h3, h4] with i h2 h5 h6 h7 h8 h9
    rw [h5, h2.mul _ h6 _ h7]
    simp only [Pi.add_apply, Pi.mul_apply, h8, h9]
  · refine germ_eq_zero.2 ?_
    filter_upwards [h, mem_prodField.1 hx] with i h1 h2
    exact h1.const _ h2

theorem germ_der {D : ι → Ω → Ω} (f : ι → Ω) :
    (germ U fun i ↦ D i (rep (germ U f) i)) = germ U fun i ↦ D i (f i) :=
  germ_eq.2 ((rep_germ f).mono fun i hi ↦ by rw [hi])

variable [CharZero Ω] {r d a : ℕ} {α : Fin a → Fin r → ℕ} {κ : Fin a → Fin d}
  {e : Fin a → ι → Ω} {t : Fin r → ι → Ω} {w : ι → Ω} {F : ι → Subfield Ω}

/-- The Jacobian determinants of elements whose germs belong to `F(t, w)`, with respect to
coordinates that are chosen among the coordinates `t`, have a germ in `F(t, w)`. -/
theorem germ_jac_mem (hgen : ∀ᶠ i in U, GenPt (F i) α κ (fun j ↦ e j i) (fun j ↦ t j i) (w i))
    {n : ℕ} {M : ι → Subfield Ω} {γ : Fin n → Fin r} {D : ι → Fin n → Ω → Ω}
    (hFM : ∀ᶠ i in U, F i ≤ M i)
    (hD : ∀ᶠ i in U, Coord (M i) (F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i)))
      (fun b ↦ t (γ b) i) (D i))
    (hγ : ∀ l, l ∉ Set.range γ → ∀ᶠ i in U, t l i ∈ M i) {s : Fin n → ι → Ω}
    (hsK : ∀ b, germ U (s b) ∈ prodField U F ⊔
      Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j)))) :
    (germ U fun i ↦ jac (D i) fun b ↦ s b i) ∈ prodField U F ⊔
      Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j))) := by
  let K := prodField U F ⊔
    Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j)))
  let T := prodField U F ⊔ Subfield.closure (Set.range fun j ↦ germ U (t j))
  let δ : Fin n → UP U Ω → UP U Ω := fun b x ↦ germ U fun i ↦ D i b (rep x i)
  have hKK := prodField_sup_closure_insert_le (U := U) F t w
  have hgerm := GenPt.germ hgen
  have hδ : ∀ b, IsDer (prodField U F) (prodField U fun i ↦ F i ⊔
      Subfield.closure (insert (w i) (Set.range fun j ↦ t j i))) (δ b) := fun b ↦
    isDer_germ (by filter_upwards [hFM, hD] with i h1 h2 using (h2.der b).mono h1 le_rfl)
  have hTK : T ≤ K := sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) _
  have hδt : ∀ b l, δ b (germ U (t l)) ∈ T := by
    intro b l
    change (germ U fun i ↦ D i b (rep (germ U (t l)) i)) ∈ T
    rw [germ_der]
    by_cases hl : l ∈ Set.range γ
    · obtain ⟨b', rfl⟩ := hl
      have h1 : (germ U fun i ↦ D i b (t (γ b') i)) = if b = b' then 1 else 0 := by
        have h2 : (germ U fun _ : ι ↦ if b = b' then (1 : Ω) else 0) = if b = b' then 1 else 0 := by
          split_ifs
          · exact map_one (germ U)
          · exact map_zero (germ U)
        rw [← h2]
        exact germ_eq.2 (hD.mono fun i hi ↦ hi.dual b b')
      rw [h1]
      split_ifs
      · exact T.one_mem
      · exact T.zero_mem
    · have h1 : (germ U fun i ↦ D i b (t l i)) = 0 := by
        refine germ_eq_zero.2 ?_
        filter_upwards [hD, hγ l hl] with i h2 h3
        exact (h2.der b).const _ h3
      rw [h1]
      exact T.zero_mem
  have hδT : ∀ b, ∀ x ∈ T, δ b x ∈ T := fun b ↦ (hδ b).maps_sup_closure (hTK.trans hKK) (by
    rintro _ ⟨l, rfl⟩
    exact hδt b l)
  have hδK : ∀ b, ∀ x ∈ K, δ b x ∈ K := fun b x hx ↦
    (hδ b).maps_of_isAlgebraic hTK hKK (fun y hy ↦ hTK (hδT b y hy)) hx
      (isAlgebraic_of_hyp hgerm.coef hgerm.root hx)
  have h1 : (germ U fun i ↦ jac (D i) fun b ↦ s b i) =
      (Matrix.of fun b b' ↦ δ b (germ U (s b'))).det := by
    have h2 : (fun i ↦ jac (D i) fun b ↦ s b i) =
        (Matrix.of fun b b' ↦ fun i ↦ D i b (s b' i)).det := by
      funext i
      have h3 := (Pi.evalRingHom (fun _ : ι ↦ Ω) i).map_det
        (Matrix.of fun b b' ↦ fun i ↦ D i b (s b' i))
      exact h3.symm
    rw [h2, RingHom.map_det]
    congr 1
    ext b b'
    exact (germ_der (D := fun i ↦ D i b) (s b')).symm
  rw [h1, Matrix.det_apply]
  refine K.sum_mem fun σ _ ↦ ?_
  have h2 : ∏ b, (Matrix.of fun b b' ↦ δ b (germ U (s b'))) (σ b) b ∈ K :=
    K.prod_mem fun b _ ↦ hδK _ _ (hsK b)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h3 | h3
  · rw [h3, one_smul]
    exact h2
  · rw [h3, Units.neg_smul, one_smul]
    exact K.neg_mem h2

/-- The statement on the coefficients for one of the coordinates. Here `J` is a Jacobian
determinant. -/
theorem exists_germ_jac (hgen : ∀ᶠ i in U, GenPt (F i) α κ (fun j ↦ e j i) (fun j ↦ t j i) (w i))
    {E : ι → Subfield Ω}
    (hE : ∀ᶠ i in U, E i ≤ F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i)))
    {n : ℕ} {s : Fin (n + 1) → ι → Ω} {D : ι → Fin (n + 1) → Ω → Ω}
    (hC : ∀ᶠ i in U, Coord (F i) (E i) (fun b ↦ s b i) (D i)) (m : ℕ) (j : Fin r) :
    ∃ J : ι → Ω, (∀ᶠ i in U, J i ≠ 0) ∧
      (∀ f : ι → Ω, (∀ᶠ i in U, RegForm (F i) (E i) (D i) m (f i)) →
        (germ U fun i ↦ f i * J i ^ m) ∈
          (prodField U fun i ↦ F i ⊔ Subfield.closure ((fun l ↦ t l i) '' {j}ᶜ)) ⊔
            Subfield.closure {germ U w, germ U (t j)}) ∧
      ((∀ l, germ U (s l) ∈ prodField U F ⊔
        Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j)))) →
        germ U J ∈ prodField U F ⊔
          Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j)))) := by
  classical
  let B : ι → Subfield Ω := fun i ↦ coordSub (F i) (fun l ↦ t l i) j
  let c : ∀ i, Fin d → Polynomial (B i) := fun i ↦
    if h : ∀ b, e b i ∈ F i then coordPoly h α κ (fun l ↦ t l i) j else 0
  have hc : ∀ᶠ i in U, CurveEq (B i) (c i) (t j i) (w i) := hgen.mono fun i hi ↦ by
    simp only [c, hi.coef, implies_true, dite_true]
    exact hi.curveEq j
  have hcM : ∀ᶠ i in U, ∀ k, (c i k).natDegree ≤ ∑ b, α b j := hgen.mono fun i hi ↦ by
    simp only [c, hi.coef, implies_true, dite_true]
    exact natDegree_coordPoly hi.coef j
  have hKi : ∀ i, (B i ⊔ Subfield.closure {t j i}) ⊔ Subfield.closure {w i} =
      F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i)) := fun i ↦
    coordSub_sup_sup (F i) (fun l ↦ t l i) (w i) j
  have hLL : (prodField U fun i ↦ F i ⊔ Subfield.closure ((fun l ↦ t l i) '' {j}ᶜ)) ⊔
      Subfield.closure {germ U w, germ U (t j)} =
        (prodField U B ⊔ Subfield.closure {germ U (t j)}) ⊔ Subfield.closure {germ U w} :=
    sup_closure_insert _ _ _
  rw [hLL]
  let L := (prodField U B ⊔ Subfield.closure {germ U (t j)}) ⊔ Subfield.closure {germ U w}
  by_cases hA : ∀ᶠ i in U, ∀ x ∈ E i, IsAlgebraic (B i) x
  · -- all elements are algebraic over the other coordinates
    refine ⟨1, Eventually.of_forall fun _ ↦ one_ne_zero, fun f hf ↦ ?_, fun _ ↦ ?_⟩
    · refine (germ_mem_of_curveEq (N := 0) hc hcM ?_).2
      filter_upwards [hA, hf, hE] with i h1 h2 h3
      have h4 : f i * (1 : ι → Ω) i ^ m = f i := by simp
      rw [h4]
      refine ⟨by rw [hKi]; exact h3 h2.1, fun V hV hB ↦ ?_⟩
      have h5 : f i ∈ V := by
        refine hV.mem_of_isIntegral (B := (B i).toSubring) hB (by rw [hKi]; exact h3 h2.1) ?_
        exact (h1 _ h2.1).isIntegral
      exact ⟨fun _ ↦ h5, fun _ ↦ by rw [pow_zero, mul_one]; exact h5⟩
    · rw [map_one]
      exact Subfield.one_mem _
  · -- a transcendence basis of `E` over some of the coordinates
    rw [← Ultrafilter.eventually_not] at hA
    have h1 : ∀ᶠ i in U, ∃ q : Finset (Fin r) × (Fin n → Fin r),
        (q.1 : Set (Fin r)) ∪ Set.range q.2 = {j}ᶜ ∧
        (∃ D', Coord (F i ⊔ Subfield.closure ((fun l ↦ t l i) '' q.1))
          (F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i))) (fun b ↦ s b i) D') ∧
        ∃ D', Coord (F i ⊔ Subfield.closure ((fun l ↦ t l i) '' q.1))
          (F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i)))
          (Fin.snoc ((fun l ↦ t l i) ∘ q.2) (t j i) : Fin (n + 1) → Ω) D' := by
      filter_upwards [hgen, hE, hC, hA] with i h2 h3 h4 h5
      push Not at h5
      obtain ⟨x, hx, hxt⟩ := h5
      obtain ⟨S, β, h6, h7, h8⟩ := exists_coords h2 h3 h4 hx hxt
      exact ⟨(S, β), h6, h7, h8⟩
    obtain ⟨⟨S, β⟩, hq⟩ := eventually_exists.1 h1
    obtain ⟨i₀, hi₀⟩ := hq.exists
    have hSβ : (S : Set (Fin r)) ∪ Set.range β = {j}ᶜ := hi₀.1
    obtain ⟨D₂, hD₂⟩ := (hq.mono fun i hi ↦ hi.2.2).choice
    let M : ι → Subfield Ω := fun i ↦ F i ⊔ Subfield.closure ((fun l ↦ t l i) '' S)
    have hMB : ∀ i, M i ⊔ Subfield.closure (Set.range ((fun l ↦ t l i) ∘ β)) = B i := by
      intro i
      rw [sup_assoc, ← Subfield.closure_union, Set.range_comp, ← Set.image_union, hSβ]
      rfl
    refine ⟨fun i ↦ jac (D₂ i) fun b ↦ s b i, ?_, fun f hf ↦ ?_, fun hs ↦ ?_⟩
    · filter_upwards [hq, hD₂] with i h2 h3
      obtain ⟨D₁, hD₁⟩ := h2.2.1
      exact hD₁.jac_ne_zero h3
    · let y : ι → Ω := fun i ↦ derivP (c i) (t j i) (w i) ^ (2 * m) *
        (f i * jac (D₂ i) (fun b ↦ s b i) ^ m)
      have h2 : ∀ᶠ i in U, y i ∈ (B i ⊔ Subfield.closure {t j i}) ⊔ Subfield.closure {w i} ∧
          ∀ V, IsValRing ((B i ⊔ Subfield.closure {t j i}) ⊔ Subfield.closure {w i}) V →
            (∀ x ∈ B i, x ∈ V) → (t j i ∈ V → y i ∈ V) ∧
              ((t j i)⁻¹ ∈ V → y i * (t j i)⁻¹ ^ (2 * m * ((∑ b, α b j) * (d - 1))) ∈ V) := by
        filter_upwards [hgen, hE, hC, hq, hD₂, hf, hc, hcM] with i h3 h4 h5 h6 h7 h8 h9 h10
        obtain ⟨D₁, hD₁⟩ := h6.2.1
        have h11 := (h8.pullback h5 hD₁ le_sup_left h4).change hD₁ h7
        have hfg : ∃ R : Finset Ω, F i ⊔ Subfield.closure (insert (w i)
            (Set.range fun j ↦ t j i)) = M i ⊔ Subfield.closure R := by
          refine ⟨insert (w i) (Finset.univ.image fun j ↦ t j i), le_antisymm ?_ ?_⟩
          · refine sup_le_sup le_sup_left (Subfield.closure_mono ?_)
            simp
          · refine sup_le (sup_closure_le.2 ⟨le_sup_left, ?_⟩) ?_
            · rintro _ ⟨l, -, rfl⟩
              exact mem_sup_closure (Or.inr ⟨l, rfl⟩)
            · refine le_trans (Subfield.closure_mono ?_) le_sup_right
              simp
        obtain ⟨D₃, hD₃, hreg⟩ := RegForm.generic_fibre_iter h7 hfg
        have h12 := hreg h11
        rw [hMB] at hD₃ h12
        rw [← hKi] at hD₃ h12
        exact ⟨Subfield.mul_mem _ (Subfield.pow_mem _ (derivP_mem _ _ _) _) h12.1,
          h9.regForm_bounded h10 hD₃ h12⟩
      obtain ⟨h3, h4⟩ := germ_mem_of_curveEq hc hcM h2
      have h5 : (germ U fun i ↦ derivP (c i) (t j i) (w i)) ≠ 0 :=
        germ_ne_zero.2 (hc.mono fun i hi ↦ hi.derivP_ne_zero)
      have h6 : (germ U fun i ↦ f i * jac (D₂ i) (fun b ↦ s b i) ^ m) =
          ((germ U fun i ↦ derivP (c i) (t j i) (w i)) ^ (2 * m))⁻¹ * germ U y := by
        have h7 : germ U y = (germ U fun i ↦ derivP (c i) (t j i) (w i)) ^ (2 * m) *
            germ U fun i ↦ f i * jac (D₂ i) (fun b ↦ s b i) ^ m := by
          rw [← map_pow, ← map_mul]
          rfl
        rw [h7, inv_mul_cancel_left₀ (pow_ne_zero _ h5)]
      rw [h6]
      exact L.mul_mem (L.inv_mem (L.pow_mem h3 _)) h4
    · refine germ_jac_mem hgen (M := M) (γ := Fin.snoc β j) (D := D₂)
        (Eventually.of_forall fun _ ↦ le_sup_left) ?_ ?_ hs
      · filter_upwards [hD₂] with i hi
        convert hi using 1
        funext b
        refine Fin.lastCases ?_ (fun b ↦ ?_) b <;> simp
      · intro l hl
        refine Eventually.of_forall fun i ↦ mem_sup_closure ⟨l, ?_, rfl⟩
        have hlj : l ∈ ({j}ᶜ : Set (Fin r)) := fun h2 ↦ hl ⟨Fin.last n, by
          rw [Set.mem_singleton_iff] at h2
          simp [h2]⟩
        rw [← hSβ] at hlj
        refine hlj.resolve_right ?_
        rintro ⟨b, rfl⟩
        exact hl ⟨b.castSucc, by simp⟩

/-- If the pluricanonical forms with the coefficients `g i` and `g i * s i l` are regular on `E i`,
then the germs of `s` and `g` belong to `F(t, w)`. -/
theorem germ_form_mem (hgen : ∀ᶠ i in U, GenPt (F i) α κ (fun j ↦ e j i) (fun j ↦ t j i) (w i))
    {E : ι → Subfield Ω}
    (hE : ∀ᶠ i in U, E i ≤ F i ⊔ Subfield.closure (insert (w i) (Set.range fun j ↦ t j i)))
    {n : ℕ} {s : Fin (n + 1) → ι → Ω} {D : ι → Fin (n + 1) → Ω → Ω}
    (hC : ∀ᶠ i in U, Coord (F i) (E i) (fun b ↦ s b i) (D i)) {m : ℕ} {g : ι → Ω}
    (hg0 : ∀ᶠ i in U, g i ≠ 0) (hg : ∀ᶠ i in U, RegForm (F i) (E i) (D i) m (g i))
    (hgs : ∀ l, ∀ᶠ i in U, RegForm (F i) (E i) (D i) m (g i * s l i)) :
    (∀ l, germ U (s l) ∈ prodField U F ⊔
      Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j)))) ∧
    germ U g ∈ prodField U F ⊔
      Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j))) := by
  let K := prodField U F ⊔
    Subfield.closure (insert (germ U w) (Set.range fun j ↦ germ U (t j)))
  let L : Fin r → Subfield (UP U Ω) := fun j ↦
    (prodField U fun i ↦ F i ⊔ Subfield.closure ((fun l ↦ t l i) '' {j}ᶜ)) ⊔
      Subfield.closure {germ U w, germ U (t j)}
  have hKL : ∀ j, K ≤ L j := by
    intro j
    refine sup_closure_le.2 ⟨?_, ?_⟩
    · exact (prodField_mono (Eventually.of_forall fun i ↦ le_sup_left)).trans le_sup_left
    · rintro _ (rfl | ⟨l, rfl⟩)
      · exact mem_sup_closure (Or.inl rfl)
      · by_cases hlj : l = j
        · subst hlj
          exact mem_sup_closure (Or.inr rfl)
        · exact (le_sup_left : _ ≤ L j) (germ_mem_prodField.2 (Eventually.of_forall fun i ↦
            mem_sup_closure ⟨l, hlj, rfl⟩))
  choose J hJ0 hJ hJK using exists_germ_jac hgen hE hC m
  have hJm : ∀ j, germ U (J j) ^ m ≠ 0 := fun j ↦ pow_ne_zero _ (germ_ne_zero.2 (hJ0 j))
  have hmul : ∀ (f : ι → Ω) j, (germ U fun i ↦ f i * J j i ^ m) = germ U f * germ U (J j) ^ m := by
    intro f j
    rw [← map_pow, ← map_mul]
    rfl
  have hs : ∀ l, germ U (s l) ∈ K := by
    intro l
    refine mem_of_forall_curve hgen ?_ fun j ↦ ?_
    · filter_upwards [hE, hC] with i h1 h2 using h1 (h2.mem l)
    · have h1 := hJ j _ hg
      have h2 := hJ j _ (hgs l)
      rw [hmul] at h1 h2
      have h3 : (germ U fun i ↦ g i * s l i) = germ U g * germ U (s l) := by
        rw [← map_mul]
        rfl
      have h4 := germ_ne_zero.2 hg0
      have h5 : germ U (s l) = (germ U fun i ↦ g i * s l i) * germ U (J j) ^ m *
          (germ U g * germ U (J j) ^ m)⁻¹ := by
        rw [h3, mul_inv]
        have := hJm j
        field_simp
      rw [h5]
      exact (L j).mul_mem h2 ((L j).inv_mem h1)
  refine ⟨hs, mem_of_forall_curve hgen ?_ fun j ↦ ?_⟩
  · filter_upwards [hE, hg] with i h1 h2 using h1 h2.1
  · have h1 := hJ j _ hg
    rw [hmul] at h1
    have h2 := (L j).mul_mem h1 ((L j).inv_mem ((L j).pow_mem (hKL j (hJK j hs)) m))
    rwa [mul_inv_cancel_right₀ (hJm j)] at h2

end Germ

end P0096
