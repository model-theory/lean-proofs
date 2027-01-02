module

public import Formalized.P0096.Criterion

/-!
# P0096: regular extensions are linearly disjoint from free ones

Let `F` be relatively algebraically closed in `K`, in characteristic zero, and let `y` be a
transcendence basis of `K` over `F`. If `y` is algebraically independent over a larger field `L`,
then `K` and `L` are linearly disjoint over `F`. This is a classical theorem. The proof here
specializes `L` to an ultrapower of the algebraic closure of `F`: a homomorphism of `L` into it, and
the constants on `F(y)`, extend to the algebraic closure of `L(y)`. Then `K` is mapped to constants.

## Main statements

* `P0096.linDisj_of_free`.
* `P0096.GenPt.of_root`: if the equation of `w` is irreducible, then every other root is generic.
* `P0096.GenPt.extend`: generic points of geometrically irreducible hypersurfaces.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem LinDisj.of_map {F K L : Subfield Ω} (j : Ω →+* Ω')
    (h : LinDisj (F.map j) (K.map j) (L.map j)) : LinDisj F K L := by
  intro n v hv hi
  have h1 : LinearIndependent (F.map j) fun i ↦ j (v i) := by
    rw [linInd_iff] at hi ⊢
    intro c hc hs i
    choose c' hc' hcc using hc
    rw [← hcc, hi c' hc' (j.injective ?_) i, map_zero]
    rw [map_zero, ← hs, map_sum]
    simp [hcc]
  have h2 := h n _ (fun i ↦ ⟨v i, hv i, rfl⟩) h1
  rw [linInd_iff] at h2 ⊢
  intro c hc hs i
  refine j.injective ((h2 (fun i ↦ j (c i)) (fun i ↦ ⟨_, hc i, rfl⟩) ?_ i).trans j.map_zero.symm)
  rw [← map_zero j, ← hs, map_sum]
  simp

theorem linDisj_of_free_aux [CharZero Ω] [IsAlgClosed Ω] {F K L : Subfield Ω} (hFK : F ≤ K)
    (hFL : F ≤ L) (hK : ∀ x ∈ K, IsAlgebraic F x → x ∈ F) {σ : Type*} {y : σ → Ω}
    (hyK : ∀ i, y i ∈ K) (hy : AlgebraicIndependent L y)
    (halg : ∀ x ∈ K, IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range y)) x) : LinDisj F K L := by
  let T := F ⊔ Subfield.closure (Set.range y)
  have hTK : T ≤ K := sup_closure_le.2 ⟨hFK, by rintro _ ⟨i, rfl⟩; exact hyK i⟩
  have hacl : ∀ M : Subfield Ω, F ≤ M → M ≤ K → LinDisj F M (acl F) := fun M hM hMK ↦
    linDisj_of_isAlgebraic hM (le_acl F) (fun x hx hx' ↦ hK x (hMK hx) hx') fun x hx ↦ mem_acl.1 hx
  obtain ⟨ι, U, ψ, hψ, hψk, hψc⟩ := exists_homOn_ultrapower (kS := acl F) (g := fun x ↦ x)
    (k' := acl F) ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ fun _ hx ↦ hx
  have hTU : LinDisj (F.map (cst U)) (T.map (cst U)) (prodField U fun _ ↦ acl F) :=
    ((hacl T le_sup_left hTK).map (cst U)).trans_prodField U (map_cst_top U T)
  -- the homomorphism on `L(y)`
  obtain ⟨φ, hφ, hφT, hφL⟩ := HomOn.glue (F' := F.map (cst U)) (A' := T.map (cst U))
    (L' := prodField U fun _ ↦ acl F) (homOn_of_hom (cst U) (T : Set Ω)) (hψ.mono
      (T := (L : Set Ω)) fun _ _ ↦ trivial) le_sup_left hFL
    (fun x hx ↦ (hψc x (le_acl F hx)).symm) (linDisj_of_algebraicIndependent hFL hy)
    (fun y ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩) (fun x hx ↦ ⟨x, hx, rfl⟩) (fun x _ ↦ hψk x) hTU
  -- its extension to the algebraic closure
  obtain ⟨θ, hθ, -, hθφ⟩ := hφ.exists_extend_algebraic (le_acl _) (fun x hx ↦ mem_acl.1 hx)
    (P := acl ⊤) fun x _ ↦ le_acl _ (trivial : φ x ∈ (⊤ : Subfield (UP U Ω)))
  have hKacl : K ≤ acl (T ⊔ L) := fun x hx ↦ mem_acl.2 (isAlgebraic_mono le_sup_left (halg x hx))
  have hθT : ∀ x ∈ T, θ x = cst U x := fun x hx ↦ by
    rw [hθφ x ((le_sup_left : T ≤ T ⊔ L) hx), hφT x hx]
  have hθL : ∀ x ∈ L, θ x = ψ x := fun x hx ↦ by
    rw [hθφ x ((le_sup_right : L ≤ T ⊔ L) hx), hφL x hx]
  have hθK := hθ.mono (T := (K : Set Ω)) hKacl
  have himg : ∀ (M : Subfield Ω) (hMK : M ≤ K), M ≤ T → (hθK.mono hMK).image = M.map (cst U) := by
    intro M hMK hMT
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hθT x (hMT hx)]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hθT x (hMT hx)⟩
  have hc : ∀ x ∈ K, θ x ∈ (acl T).map (cst U) := by
    intro x hx
    have h1 := (hθK.isAlgebraic_iff hTK hx).2 (halg x hx)
    rw [himg T hTK le_rfl] at h1
    have h2 : IsAlgClosed ((acl T).map (cst U)) := isAlgClosed_map _ _
    refine mem_of_isAlgClosed (isAlgebraic_mono ?_ h1)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, le_acl T hz, rfl⟩
  have hdisj : LinDisj (F.map (cst U)) hθK.image (prodField U fun _ ↦ acl F) := by
    refine LinDisj.trans_prodField U ?_ ?_
    · rw [← himg F hFK le_sup_left]
      refine linDisj_of_isAlgebraic ?_ ?_ ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hFK hx, rfl⟩
      · rw [himg F hFK le_sup_left]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, le_acl F hx, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩ hx'
        exact ⟨x, hK x hx ((hθK.isAlgebraic_iff hFK hx).1 hx'), rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [himg F hFK le_sup_left]
        have h1 := ((homOn_of_hom (cst U) ((acl F : Subfield Ω) : Set Ω)).isAlgebraic_iff
          (le_acl F) hx).2 (mem_acl.1 hx)
        refine isAlgebraic_mono ?_ h1
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact map_cst_top U _ (hc x hx)
  -- the conclusion
  intro n v hv hi
  have h1 : LinearIndependent (F.map (cst U)) fun i ↦ θ (v i) :=
    hθK.linInd (F' := F.map (cst U)) hFK (fun y ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by
      rw [hθT x ((le_sup_left : F ≤ T) hx)]
      exact hxy⟩) hv hi
  have h2 := hdisj n _ (fun i ↦ ⟨v i, hv i, rfl⟩) h1
  rw [linInd_iff] at h2 ⊢
  intro c hc hs i
  have h3 : ∀ i, c i ∈ acl (T ⊔ L) := fun i ↦ le_acl _ ((le_sup_right : L ≤ T ⊔ L) (hc i))
  have h4 := h2 (fun i ↦ θ (c i)) (fun i ↦ by rw [hθL _ (hc i)]; exact hψk _) (by
    rw [← hθ.zero', ← hs, hθ.toSubring.sum _ _ fun i ↦ Subfield.mul_mem _ (h3 i) (hKacl (hv i))]
    exact Finset.sum_congr rfl fun i _ ↦ (hθ.mul _ (h3 i) _ (hKacl (hv i))).symm) i
  exact (hθ.eq_zero (h3 i)).1 h4

/-- Let `F` be relatively algebraically closed in `K`, and let `y` be a transcendence basis of `K`
over `F` that is algebraically independent over `L`. Then `K` and `L` are linearly disjoint over
`F`. -/
theorem linDisj_of_free [CharZero Ω] {F K L : Subfield Ω} (hFK : F ≤ K) (hFL : F ≤ L)
    (hK : ∀ x ∈ K, IsAlgebraic F x → x ∈ F) {σ : Type*} {y : σ → Ω} (hyK : ∀ i, y i ∈ K)
    (hy : AlgebraicIndependent L y)
    (halg : ∀ x ∈ K, IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range y)) x) : LinDisj F K L := by
  let j := algebraMap Ω (AlgebraicClosure Ω)
  have hmon : ∀ {B C : Subfield Ω}, B ≤ C → B.map j ≤ C.map j := by
    rintro B C h _ ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩
  have key : ∀ (B : Subfield Ω) (x : Ω), IsAlgebraic (B.map j) (j x) ↔ IsAlgebraic B x := by
    intro B x
    have h1 := (homOn_of_hom j ((⊤ : Subfield Ω) : Set Ω)).isAlgebraic_iff (F := B) le_top
      (x := x) trivial
    have h2 : ((homOn_of_hom j ((⊤ : Subfield Ω) : Set Ω)).mono
        (fun _ _ ↦ trivial : (B : Set Ω) ⊆ _)).image = B.map j := by
      ext z
      exact ⟨fun ⟨a, ha, haz⟩ ↦ ⟨a, ha, haz⟩, fun ⟨a, ha, haz⟩ ↦ ⟨a, ha, haz⟩⟩
    rw [h2] at h1
    exact h1
  refine LinDisj.of_map j (linDisj_of_free_aux (hmon hFK) (hmon hFL) ?_ (y := fun i ↦ j (y i))
    (fun i ↦ ⟨_, hyK i, rfl⟩) ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩ hx'
    exact ⟨x, hK x hx ((key F x).1 hx'), rfl⟩
  · exact (algebraicIndependent_map_iff j).2 hy
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : F.map j ⊔ Subfield.closure (Set.range fun i ↦ j (y i)) =
        (F ⊔ Subfield.closure (Set.range y)).map j := by
      rw [map_sup_closure, ← Set.range_comp]
      rfl
    rw [h1]
    exact (key _ x).2 (halg x hx)

/-! ### Generic points -/

section GenPt

variable {F L : Subfield Ω} {r d s : ℕ} {α : Fin s → Fin r → ℕ} {κ : Fin s → Fin d}
  {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}

/-- The field that is generated by a point is algebraic over the field of the first coordinates. -/
theorem isAlgebraic_of_hyp (he : ∀ j, e j ∈ F) (h : hyp α κ e t w = 0) {x : Ω}
    (hx : x ∈ F ⊔ Subfield.closure (insert w (Set.range t))) :
    IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range t)) x := by
  obtain ⟨c, hc, hcw⟩ := GenPt.exists_coeff he h
  rw [sup_closure_insert] at hx
  exact isAlgebraic_sup_closure (by rintro _ rfl; exact isAlgebraic_of_root hc hcw) hx

/-- If the powers of a root `w` of a monic polynomial of degree `d` are linearly independent up to
`w ^ (d - 1)`, then this polynomial is the minimal polynomial of `w`. -/
theorem minpoly_eq_of_linearIndependent {K : Subfield Ω} {d : ℕ} {c : Fin d → K} {w : Ω}
    (h0 : w ^ d + ∑ k, (c k : Ω) * w ^ (k : ℕ) = 0)
    (hi : LinearIndependent K fun k : Fin d ↦ w ^ (k : ℕ)) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).Monic ∧
      (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).natDegree = d ∧
      Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) =
        minpoly K w := by
  let g : Polynomial K := ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  let q : Polynomial K := Polynomial.X ^ d + g
  change q.Monic ∧ q.natDegree = d ∧ q = minpoly K w
  have hg : g.degree < d := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2
      fun k _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 k.2))
  have hq : q.Monic := Polynomial.monic_X_pow_add hg
  have hqd : q.degree = d := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact hg
  have hq0 : Polynomial.aeval w q = 0 := by
    rw [← h0]
    simp only [q, g, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    rfl
  refine ⟨hq, Polynomial.natDegree_eq_of_degree_eq_some hqd,
    minpoly.unique K w hq hq0 fun p hp hpw ↦ ?_⟩
  by_contra hlt
  rw [not_le, hqd] at hlt
  have h2 := linearIndependent_iff'.1 hi Finset.univ (fun k ↦ p.coeff k) (by
    rw [Polynomial.aeval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hp.ne_zero).2 hlt),
      Finset.sum_range] at hpw
    exact hpw)
  have h3 := h2 ⟨p.natDegree, (Polynomial.natDegree_lt_iff_degree_lt hp.ne_zero).2 hlt⟩
    (Finset.mem_univ _)
  exact one_ne_zero (hp.coeff_natDegree.symm.trans h3)

/-- If the equation of `w` is irreducible, then every other root is a generic point, too. -/
theorem GenPt.of_root (h : GenPt F α κ e t w) {w' : Ω} (hw' : hyp α κ e t w' = 0) :
    GenPt F α κ e t w' := by
  let K := F ⊔ Subfield.closure (Set.range t)
  let c : Fin d → K := fun k ↦ ⟨∑ j with κ j = k, e j * ∏ i, t i ^ α j i,
    Subfield.sum_mem _ fun j _ ↦ Subfield.mul_mem _ ((le_sup_left : F ≤ K) (h.coef j))
      (Subfield.prod_mem _ fun i _ ↦ Subfield.pow_mem _
        (mem_sup_closure (Set.mem_range_self i)) _)⟩
  obtain ⟨hq, hqd, h1⟩ := minpoly_eq_of_linearIndependent (c := c) (by
    rw [← h.root, hyp_eq]) h.irr
  have hw : IsIntegral K w := ⟨_, hq, by
    rw [h1, ← Polynomial.aeval_def, minpoly.aeval]⟩
  have hq0 : Polynomial.aeval w' (Polynomial.X ^ d + ∑ k : Fin d,
      Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) = 0 := by
    rw [← hw', hyp_eq]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    rfl
  have h2 := minpoly.eq_of_irreducible_of_monic (h1 ▸ minpoly.irreducible hw) hq0 hq
  rw [h2] at hqd
  refine ⟨h.coef, h.ind, hw', ?_⟩
  have h4 := linearIndependent_pow (K := K) w'
  exact (linearIndependent_equiv (finCongr hqd)).1 (by exact h4)

/-- If `F` is relatively algebraically closed in the field that is generated by a generic point,
then this point is generic over all extensions of `F` over which its first coordinates stay
algebraically independent. -/
theorem GenPt.extend [CharZero Ω] (h : GenPt F α κ e t w) (hL : F ≤ L)
    (hF : ∀ x ∈ F ⊔ Subfield.closure (insert w (Set.range t)), IsAlgebraic F x → x ∈ F)
    (ht : AlgebraicIndependent L t) : GenPt L α κ e t w :=
  h.of_linDisj hL (linDisj_of_free le_sup_left hL hF
    (fun i ↦ mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))) ht
    fun _ hx ↦ isAlgebraic_of_hyp h.coef h.root hx)

end GenPt

end P0096
