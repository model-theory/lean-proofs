module

public import Formalized.P0096.Pairs
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# P0096: change of the base field

If `F ⪯ₐ M` and if `M` and `L` are linearly disjoint over `F`, then `L ⪯ₐ M ⊔ L`. For the proof let
`E` be an extension of general type of `L` inside `M ⊔ L`. It is defined over a finitely generated
field `L₀` between `F` and `L`. There is a homomorphism of `L₀` into an ultrapower of the algebraic
closure of `F`, and it extends to `M ⊔ L₀` by the constants on `M`. By the geometric Lang
conjecture, almost all entries of the image of `E` generate extensions of general type of `acl F`
inside `M ⊔ acl F`. So they belong to `acl F`, and it follows that `E` is equal to `L`.

## Main statements

* `P0096.exists_homOn_ultrapower`: every homomorphism of a subfield of `Ω` into an algebraically
  closed field `k'` extends to `Ω`, with values in an ultrapower of `k'`.
* `P0096.linDisj_prodField_cst`: an ultrapower of `A` and the constants are linearly disjoint
  over `A`.
* `P0096.GeneralTypeCore.Adm.sup`: Fact 2.3(v) of the paper, the direction that is not formal.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem isAlgClosed_of_closed [IsAlgClosed Ω] {k : Subfield Ω}
    (h : ∀ x : Ω, IsAlgebraic k x → x ∈ k) : IsAlgClosed k := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr ↦ ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (k := Ω) p hirr.degree_pos.ne'
  have hxk := h x ⟨p, hirr.ne_zero, hx⟩
  refine ⟨⟨x, hxk⟩, Subtype.ext ?_⟩
  rw [← Polynomial.coe_aeval_eq_eval]
  exact (Polynomial.aeval_algebraMap_apply Ω (⟨x, hxk⟩ : k) p).symm.trans hx

/-- A homomorphism from a field into an algebraically closed field extends to finitely generated
algebras. -/
theorem exists_homOn_adjoin {kS : Subfield Ω} {g : Ω → Ω'} (hg : HomOn g (kS : Set Ω))
    {k' : Subfield Ω'} [IsAlgClosed k'] (hgk : ∀ x ∈ kS, g x ∈ k') (X : Finset Ω) :
    ∃ f : Ω → Ω', (∀ x, f x ∈ k') ∧ HomOn f (Algebra.adjoin kS (X : Set Ω) : Set Ω) ∧
      ∀ x ∈ kS, f x = g x := by
  classical
  let R := Algebra.adjoin kS (X : Set Ω)
  let j : kS →+* k' := hg.toFieldHom.codRestrict k' fun x ↦ hgk x x.2
  let _ : Algebra kS k' := j.toAlgebra
  have : Algebra.FiniteType kS R := (Subalgebra.fg_iff_finiteType R).1 ⟨X, rfl⟩
  obtain ⟨σ, -⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := kS) (K := k')
    (one_ne_zero : (1 : R) ≠ 0)
  let f : Ω → Ω' := fun x ↦ if h : x ∈ R then (σ ⟨x, h⟩ : k') else 0
  have hf : ∀ (x : Ω) (h : x ∈ R), f x = (σ ⟨x, h⟩ : k') := fun x h ↦ by simp only [f, h, dite_true]
  refine ⟨f, fun x ↦ ?_, ⟨?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · by_cases h : x ∈ R
    · rw [hf x h]; exact Subtype.prop _
    · simp only [f, h, dite_false]; exact k'.zero_mem
  · rw [hf 1 R.one_mem]
    exact congrArg Subtype.val (map_one σ)
  · rw [hf x hx, hf y hy, hf _ (R.add_mem hx hy)]
    exact congrArg Subtype.val (map_add σ ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [hf x hx, hf y hy, hf _ (R.mul_mem hx hy)]
    exact congrArg Subtype.val (map_mul σ ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [hf x (R.algebraMap_mem ⟨x, hx⟩)]
    exact congrArg Subtype.val (σ.commutes ⟨x, hx⟩)

/-- A homomorphism from a field into an algebraically closed field `k'` extends to every larger
field, with values in an ultrapower of `k'`. -/
theorem exists_homOn_ultrapower {kS : Subfield Ω} {g : Ω → Ω'} (hg : HomOn g (kS : Set Ω))
    {k' : Subfield Ω'} [IsAlgClosed k'] (hgk : ∀ x ∈ kS, g x ∈ k') :
    ∃ (ι : Type) (U : Ultrafilter ι) (ψ : Ω → UP U Ω'), HomOn ψ ((⊤ : Subfield Ω) : Set Ω) ∧
      (∀ x, ψ x ∈ prodField U fun _ ↦ k') ∧ ∀ x ∈ kS, ψ x = cst U (g x) := by
  classical
  choose f hfk hf hfg using fun X : Finset Ω ↦ exists_homOn_adjoin hg hgk X
  let U : Ultrafilter (Finset Ω) := Ultrafilter.of atTop
  have hU : ∀ x : Ω, ∀ᶠ X in (U : Filter (Finset Ω)), x ∈ X := fun x ↦ by
    have h1 : ∀ᶠ X in (atTop : Filter (Finset Ω)), x ∈ X := by
      filter_upwards [eventually_ge_atTop ({x} : Finset Ω)] with X hX
      exact hX (Finset.mem_singleton_self x)
    exact Ultrafilter.of_le _ h1
  have hadj : ∀ {X : Finset Ω} {x : Ω}, x ∈ X → x ∈ Algebra.adjoin kS (X : Set Ω) := fun hx ↦
    Algebra.subset_adjoin (Finset.mem_coe.2 hx)
  refine ⟨Finset Ω, U, fun x ↦ germ U fun X ↦ f X x, ⟨?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩,
    fun x ↦ germ_mem_prodField.2 (Eventually.of_forall fun X ↦ hfk X x), fun x hx ↦ ?_⟩
  · rw [← map_one (germ U)]
    exact germ_eq.2 (Eventually.of_forall fun X ↦ (hf X).one)
  · rw [← map_add]
    refine germ_eq.2 ?_
    filter_upwards [hU x, hU y] with X hx hy
    exact (hf X).add x (hadj hx) y (hadj hy)
  · rw [← map_mul]
    refine germ_eq.2 ?_
    filter_upwards [hU x, hU y] with X hx hy
    exact (hf X).mul x (hadj hx) y (hadj hy)
  · exact germ_eq.2 (Eventually.of_forall fun X ↦ hfg X x hx)

/-- The ultrapower of a subfield `A` of `Ω` and the constants are linearly disjoint over `A`. -/
theorem linDisj_prodField_cst {ι : Type} (U : Ultrafilter ι) (A : Subfield Ω) :
    LinDisj (A.map (cst U)) (prodField U fun _ ↦ A) ((⊤ : Subfield Ω).map (cst U)) := by
  intro n v hv hi
  rw [linInd_iff] at hi ⊢
  intro c hc hs
  choose y _ hy using hc
  choose f hfA hf using fun j ↦ exists_rep (hv j)
  obtain ⟨m, b, -, hb, g, hg, hyb⟩ := exists_basis_of_mem (le_top : A ≤ ⊤) (x := y)
    (fun _ ↦ trivial)
  rw [linInd_iff] at hb
  -- the relation at almost all indices
  have h1 : ∀ᶠ i in (U : Filter ι), ∑ j, y j * f j i = 0 := by
    refine germ_eq_zero.1 ?_
    rw [← hs]
    have h2 : (fun i ↦ ∑ j, y j * f j i) = ∑ j, (fun _ ↦ y j) * f j := by
      funext i
      simp
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hf, ← hy j]
    rfl
  have h2 : ∀ k, ∑ j, cst U (g j k) * v j = 0 := by
    intro k
    have h3 : ∑ j, cst U (g j k) * v j = germ U fun i ↦ ∑ j, g j k * f j i := by
      have h4 : (fun i ↦ ∑ j, g j k * f j i) = ∑ j, (fun _ ↦ g j k) * f j := by
        funext i
        simp
      rw [h4, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hf]
      rfl
    rw [h3]
    refine germ_eq_zero.2 (h1.mono fun i hi ↦ ?_)
    refine hb (fun k ↦ ∑ j, g j k * f j i)
      (fun k ↦ A.sum_mem fun j _ ↦ A.mul_mem (hg j k) (hfA j i)) ?_ k
    rw [← hi]
    simp_rw [hyb, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  intro j
  have h3 : ∀ k, g j k = 0 := fun k ↦ (cst U).injective (by
    rw [map_zero]
    exact hi (fun j ↦ cst U (g j k)) (fun j ↦ ⟨_, hg j k, rfl⟩) (h2 k) j)
  rw [← hy j, hyb j, Finset.sum_eq_zero fun k _ ↦ by rw [h3, zero_mul], map_zero]

/-- If a homomorphism of `A ⊔ L` maps `A` into `A'` and `L` into `L'`, and if `A`, `L` are linearly
disjoint over `F` and `A'`, `L'` over the image of `F`, then only elements of `L` are mapped into
`L'`. -/
theorem HomOn.mem_of_apply_mem {F A L : Subfield Ω} {F' A' L' : Subfield Ω'} {φ : Ω → Ω'}
    (hφ : HomOn φ ((A ⊔ L : Subfield Ω) : Set Ω)) (hFA : F ≤ A) (hFL : F ≤ L)
    (hF' : ∀ y ∈ F', ∃ x ∈ F, φ x = y) (hA' : ∀ x ∈ A, φ x ∈ A') (hL' : ∀ x ∈ L, φ x ∈ L')
    (H' : LinDisj F' A' L') {x : Ω} (hx : x ∈ A ⊔ L) (hx' : φ x ∈ L') : x ∈ L := by
  have hAs : A ≤ A ⊔ L := le_sup_left
  have hLs : L ≤ A ⊔ L := le_sup_right
  rw [sup_comm] at hx
  obtain ⟨z, hz, hz0, hzx⟩ := exists_common_denominator (ι := Unit) (c := fun _ ↦ x) fun _ ↦ hx
  obtain ⟨m, b, hb, hbi, g, hg, hy⟩ := exists_expansion (F' := L) (L := A) hFL hFA
    (y := ![z, z * x]) (by
      rw [Fin.forall_fin_two]
      exact ⟨hz, hzx ()⟩)
  have h0 : z = ∑ k, g 0 k * b k := hy 0
  have h1 : z * x = ∑ k, g 1 k * b k := hy 1
  have hi : LinearIndependent L' (fun k ↦ φ (b k)) :=
    H' m _ (fun k ↦ hA' _ (hb k)) (hφ.linInd (hFA.trans hAs) hF' (fun k ↦ hAs (hb k)) hbi)
  rw [linInd_iff] at hi
  have hmul : ∀ i k, φ (g i k * b k) = φ (g i k) * φ (b k) := fun i k ↦
    hφ.mul _ (hLs (hg i k)) _ (hAs (hb k))
  have hmem : ∀ i k, g i k * b k ∈ A ⊔ L := fun i k ↦ Subfield.mul_mem _ (hLs (hg i k)) (hAs (hb k))
  have hzA : z ∈ A ⊔ L := by
    rw [h0]
    exact Subfield.sum_mem _ fun k _ ↦ hmem 0 k
  rw [sup_comm] at hx
  have h2 : ∑ k, (φ x * φ (g 0 k) - φ (g 1 k)) * φ (b k) = 0 := by
    have h3 : φ x * φ z = φ (z * x) := by rw [mul_comm z, hφ.mul x hx z hzA]
    rw [h1, h0, hφ.toSubring.sum _ _ (hmem 0), hφ.toSubring.sum _ _ (hmem 1),
      Finset.mul_sum] at h3
    simp_rw [hmul] at h3
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [h3, sub_self]
  have h3 := hi _ (fun k ↦ L'.sub_mem (L'.mul_mem hx' (hL' _ (hg 0 k))) (hL' _ (hg 1 k))) h2
  obtain ⟨k, hk⟩ : ∃ k, g 0 k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz0 (by rw [h0]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hcon k, zero_mul])
  have h4 : x * g 0 k - g 1 k = 0 := by
    have h5 : x * g 0 k ∈ A ⊔ L := Subfield.mul_mem _ hx (hLs (hg 0 k))
    refine (hφ.eq_zero (Subfield.sub_mem _ h5 (hLs (hg 1 k)))).1 ?_
    rw [hφ.toSubring.sub h5 (hLs (hg 1 k)), hφ.mul x hx _ (hLs (hg 0 k))]
    exact h3 k
  rw [eq_div_of_mul_eq hk (sub_eq_zero.1 h4)]
  exact L.div_mem (hg 1 k) (hg 0 k)

theorem map_cst_top {ι : Type} (U : Ultrafilter ι) (A : Subfield Ω) :
    A.map (cst U) ≤ (⊤ : Subfield Ω).map (cst U) := by
  rintro _ ⟨x, -, rfl⟩
  exact ⟨x, trivial, rfl⟩

/-- A field of constants that is linearly disjoint from the constants `A` is linearly disjoint from
the ultrapower of `A`. -/
theorem LinDisj.trans_prodField {ι : Type} (U : Ultrafilter ι) {F M : Subfield (UP U Ω)}
    {A : Subfield Ω} (h : LinDisj F M (A.map (cst U))) (hM : M ≤ (⊤ : Subfield Ω).map (cst U)) :
    LinDisj F M (prodField U fun _ ↦ A) := by
  have h2 := (linDisj_prodField_cst U A).symm (map_cst_le fun x hx ↦ Eventually.of_forall
    fun _ ↦ hx) (map_cst_top U A)
  exact h.trans_right (h2.mono_left (sup_le (map_cst_top U A) hM))

namespace GeneralTypeCore

variable {G : GeneralTypeCore} [CharZero Ω]

/-- The theorem on the change of the base field inside an algebraically closed field. -/
theorem Adm.sup_aux [IsAlgClosed Ω] {F M L : Subfield Ω} (h : G.Adm F M) (hL : F ≤ L)
    (hd : LinDisj F M L) : G.Adm L (M ⊔ L) := by
  classical
  refine ⟨le_sup_right, fun E hE hG ↦ ?_⟩
  obtain ⟨S, rfl⟩ := G.fg hG
  -- a finitely generated base field
  obtain ⟨T₁, hT₁, hTS⟩ := exists_finset_linDisj hL S
  have h1 : (S : Set Ω) ⊆ Subfield.closure ((M : Set Ω) ∪ L) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
    exact (sup_closure_le.1 hE).2
  obtain ⟨R, hR, hSR⟩ := exists_finset_subset_closure S.finite_toSet h1
  let T : Finset Ω := T₁ ∪ R.filter (· ∈ L)
  have hT : (T : Set Ω) ⊆ L := by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact hT₁ hx
    · exact (Finset.mem_filter.1 hx).2
  let L₀ := F ⊔ Subfield.closure (T : Set Ω)
  have hFL₀ : F ≤ L₀ := le_sup_left
  have hL₀ : L₀ ≤ L := sup_closure_le.2 ⟨hL, hT⟩
  have hT₁L₀ : F ⊔ Subfield.closure (T₁ : Set Ω) ≤ L₀ := by
    refine sup_le_sup_left (Subfield.closure_mono ?_) F
    exact fun x hx ↦ Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  have hSM : L₀ ⊔ Subfield.closure (S : Set Ω) ≤ M ⊔ L₀ := by
    refine sup_closure_le.2 ⟨le_sup_right, fun x hx ↦ ?_⟩
    refine (Subfield.closure_le.2 fun y hy ↦ ?_ : Subfield.closure (R : Set Ω) ≤ _) (hSR hx)
    rcases hR hy with hy' | hy'
    · exact (le_sup_left : M ≤ _) hy'
    · exact (le_sup_right : L₀ ≤ _) (mem_sup_closure (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hy, hy'⟩))))
  have hG₀ : G.GT L₀ (L₀ ⊔ Subfield.closure (S : Set Ω)) := by
    have h2 := hTS.base_right hT₁L₀ hL₀ le_sup_left
    have h3 : L₀ ⊔ ((F ⊔ Subfield.closure (T₁ : Set Ω)) ⊔ Subfield.closure (S : Set Ω)) =
        L₀ ⊔ Subfield.closure (S : Set Ω) := by
      rw [← sup_assoc, sup_eq_left.2 hT₁L₀]
    rw [h3] at h2
    refine G.descend hL₀ le_sup_left h2 ?_
    rwa [← sup_assoc, sup_eq_left.2 hL₀]
  -- a homomorphism of `L₀` into an ultrapower of the algebraic closure of `F`
  let k := acl F
  have hk : IsAlgClosed k := isAlgClosed_acl F
  obtain ⟨ι, U, ψ, hψ, hψk, hψc⟩ := exists_homOn_ultrapower (kS := k) (g := fun x ↦ x) (k' := k)
    ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ fun _ hx ↦ hx
  have hdk : LinDisj (F.map (cst U)) (M.map (cst U)) (prodField U fun _ ↦ k) :=
    (h.linDisj_acl.map (cst U)).trans_prodField U (map_cst_top U M)
  obtain ⟨φ, hφ, hφM, hφL⟩ := HomOn.glue (F' := F.map (cst U)) (A' := M.map (cst U))
    (L' := prodField U fun _ ↦ k) (homOn_of_hom (cst U) (M : Set Ω)) (hψ.mono (T := (L₀ : Set Ω))
      fun _ _ ↦ trivial) h.1 hFL₀ (fun x hx ↦ (hψc x (le_acl F hx)).symm) (hd.mono_right hL₀)
    (fun y ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩) (fun x hx ↦ ⟨x, hx, rfl⟩) (fun x _ ↦ hψk x) hdk
  have hφE : HomOn φ ((L₀ ⊔ Subfield.closure (S : Set Ω) : Subfield Ω) : Set Ω) := hφ.mono hSM
  have hG₁ := hG₀.image hφE le_sup_left
  let L₁ := Subfield.closure (φ '' (L₀ : Set Ω))
  have hφF : ∀ x ∈ F, φ x = cst U x := fun x hx ↦ hφM x (h.1 hx)
  have hL₁k : L₁ ≤ prodField U fun _ ↦ k := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hφL x hx]
    exact hψk x
  have hkp : k.map (cst U) ≤ prodField U fun _ ↦ k :=
    map_cst_le fun x hx ↦ Eventually.of_forall fun _ ↦ hx
  -- square roots
  have hroot : ∀ x : UP U Ω, ∃ y : UP U Ω, y ^ 2 = x ^ 5 - 1 ∧
      (x ∈ (prodField U fun _ ↦ k) → y ∈ prodField U fun _ ↦ k) := by
    intro x
    by_cases hx : x ∈ prodField U fun _ ↦ k
    · obtain ⟨g, hg, rfl⟩ := exists_rep hx
      choose y hy using fun i ↦
        IsAlgClosed.exists_pow_nat_eq ((⟨g i, hg i⟩ : k) ^ 5 - 1) (n := 2) (by norm_num)
      refine ⟨germ U fun i ↦ (y i : Ω), ?_, fun _ ↦ germ_mem_prodField.2
        (Eventually.of_forall fun i ↦ (y i).2)⟩
      rw [← map_pow, ← map_pow, ← map_one (germ U), ← map_sub]
      exact germ_eq.2 (Eventually.of_forall fun i ↦ congrArg Subtype.val (hy i))
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 5 - 1) (n := 2) (by norm_num)
      exact ⟨y, hy, fun h ↦ absurd h hx⟩
  choose f hf hfk using hroot
  let T' : Finset (UP U Ω) := T.image φ
  let E₁ := k.map (cst U) ⊔ Subfield.closure ((T' : Set (UP U Ω)) ∪ f '' T')
  have hkc : IsAlgClosed (k.map (cst U)) := isAlgClosed_map k (cst U)
  have hE₁ : G.GT (k.map (cst U)) E₁ := gt_closure_union hf T'
  have hT'k : ∀ x ∈ T', x ∈ prodField U fun _ ↦ k := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hL₁k (Subfield.subset_closure ⟨y, mem_sup_closure hy, rfl⟩)
  have hE₁k : E₁ ≤ prodField U fun _ ↦ k := by
    refine sup_closure_le.2 ⟨hkp, ?_⟩
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hT'k x hx
    · exact hfk y (hT'k y hy)
  have hL₁E₁ : L₁ ≤ E₁ := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    refine hφ.maps_sup_closure (F := F) (S := T) le_sup_right (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx
    · rw [hφF x hx]
      exact (le_sup_left : k.map (cst U) ≤ _) ⟨x, le_acl F hx, rfl⟩
    · exact mem_sup_closure (Or.inl (Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx)))
  -- an extension of general type of the constants
  let E₂ := E₁ ⊔ Subfield.closure
    (φ '' ((L₀ ⊔ Subfield.closure (S : Set Ω) : Subfield Ω) : Set Ω))
  have hE₂ : G.GT (k.map (cst U)) E₂ := G.fibre _ hE₁ (G.mono hL₁E₁ hG₁)
  have hE₂M : E₂ ≤ prodField U fun _ ↦ M ⊔ k := by
    refine sup_le (hE₁k.trans (prodField_mono (Eventually.of_forall fun _ ↦ le_sup_right)))
      (Subfield.closure_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine hφ.maps_sup_closure (F := M) (S := L₀) ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · rw [Subfield.closure_eq]
    · rw [hφM x hx]
      exact cst_mem_prodField.2 ((le_sup_left : M ≤ _) hx)
    · rw [hφL x hx]
      exact prodField_mono (Eventually.of_forall fun _ ↦ le_sup_right) (hψk x)
    · rw [Subfield.closure_eq]
      exact hSM hx
  obtain ⟨X, hX⟩ := G.fg hE₂
  have hE₂k : E₂ ≤ prodField U fun _ ↦ k := by
    have h2 : Set.range (fun x : X ↦ germ U (rep (x : UP U Ω))) = X := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        dsimp only
        rw [germ_rep]
        exact y.2
      · exact fun hx ↦ ⟨⟨x, hx⟩, germ_rep x⟩
    have h3 : G.GT (k.map (cst U)) (k.map (cst U) ⊔
        Subfield.closure (Set.range fun x : X ↦ germ U (rep (x : UP U Ω)))) := by
      rw [h2, ← hX]
      exact hE₂
    have h4 : ∀ᶠ i in U, ∀ x : X, rep (x : UP U Ω) i ∈ M ⊔ k := eventually_forall.2 fun x ↦
      mem_prodField.1 (hE₂M (by rw [hX]; exact mem_sup_closure x.2))
    rw [hX]
    refine sup_closure_le.2 ⟨hkp, fun x hx ↦ ?_⟩
    refine mem_prodField.2 ?_
    filter_upwards [h3.eventually, h4] with i hi hi'
    refine h.sup_acl.2 _ (sup_closure_le.2 ⟨le_sup_right, ?_⟩) hi
      (mem_sup_closure ⟨⟨x, hx⟩, rfl⟩)
    rintro _ ⟨y, rfl⟩
    exact hi' y
  refine sup_closure_le.2 ⟨le_rfl, fun s hs ↦ hL₀ ?_⟩
  refine hφ.mem_of_apply_mem (F' := F.map (cst U)) (A' := M.map (cst U))
    (L' := prodField U fun _ ↦ k) h.1 hFL₀ ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_) hdk
    (hSM (mem_sup_closure hs)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, hφF x hx⟩
  · rw [hφM x hx]
    exact ⟨x, hx, rfl⟩
  · rw [hφL x hx]
    exact hψk x
  · exact hE₂k ((le_sup_right : _ ≤ E₂) (Subfield.subset_closure ⟨s, mem_sup_closure hs, rfl⟩))

/-- Fact 2.3(v) of the paper, the direction that is not formal: an admissible extension of `F`
stays admissible over every field `L` such that `M` and `L` are linearly disjoint over `F`. -/
theorem Adm.sup {F M L : Subfield Ω} (h : G.Adm F M) (hL : F ≤ L) (hd : LinDisj F M L) :
    G.Adm L (M ⊔ L) := by
  let j := algebraMap Ω (AlgebraicClosure Ω)
  have hmon : ∀ {A B : Subfield Ω}, A ≤ B → A.map j ≤ B.map j := fun h ↦
    (Subfield.gc_map_comap j).monotone_l h
  have h1 := (h.map j).sup_aux (hmon hL) (hd.map j)
  refine ⟨le_sup_right, fun E hE hG ↦ ?_⟩
  have h2 : E.map j ≤ M.map j ⊔ L.map j := by
    rw [← Subfield.map_sup]
    exact hmon hE
  have h3 := h1.2 _ h2 ((G.map j L E).2 hG)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h3 ⟨x, hx, rfl⟩
  exact j.injective hyx ▸ hy

end GeneralTypeCore

end P0096
