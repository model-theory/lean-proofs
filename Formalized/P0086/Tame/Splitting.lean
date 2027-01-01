module

public import Formalized.P0086.Tame.Defect
import Formalized.P0086.Tame.CrossedHom
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Trace.Basic

/-!
# P0086: algebraically maximal valued fields are defectless

Let `(K, V)` be a henselian valued field whose residue field has characteristic `p > 0`, with a
`p`-divisible value group and a perfect residue field. We show: if `(K, V)` has no proper immediate
algebraic extension, then it is defectless (`ValuationSubring.IsAlgebraicallyMaximal.isDefectless`).

If `K` is not defectless, there is a finite Galois extension `N` of `K` with a nontrivial
ramification group `R`, and we may assume that `R` is commutative of exponent `p`. A crossed
homomorphism (`P0086.Tame.exists_crossedHom`) gives a finite Galois extension `N₂` of `K` that
contains `N`, and a proper subgroup `Y` of its Galois group such that `Y` and the ramification
group generate the whole Galois group. The fixed field of `Y` is a proper immediate extension of
`K`. This is the theorem of Kuhlmann, Pank and Roquette on complements of the ramification group,
in a form for finite extensions.
-/

@[expose] public section

open IsLocalRing Module

universe u

namespace ValuationSubring

/-- A finite extension is immediate if and only if the ramification index and the inertia degree are
`1`. -/
theorem isImmediate_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
    {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) :
    V.IsImmediate W ↔ extRamificationIndex hW = 1 ∧ inertiaDegree hW = 1 := by
  rw [extRamificationIndex_eq_one_iff_forall_exists_valuation_eq,
    inertiaDegree_eq_one_iff_surjective]
  constructor
  · refine fun h => ⟨h.exists_valuation_eq, fun r => ?_⟩
    obtain ⟨y, rfl⟩ := residue_surjective r
    obtain ⟨x, hx⟩ := h.exists_valuation_sub_lt_one y y.2
    have hxW : algebraMap K L x ∈ W := by
      have h1 := W.toSubring.sub_mem y.2 ((W.valuation_le_one_iff _).1 hx.le)
      rwa [sub_sub_cancel] at h1
    have hxV : x ∈ V := by rwa [← hW]
    refine ⟨residue V ⟨x, hxV⟩, ?_⟩
    rw [residueFieldMap_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      valuation_lt_one_iff]
    exact hx
  · refine fun h => ⟨hW, h.1, fun y hy => ?_⟩
    obtain ⟨r, hr⟩ := h.2 (residue W ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := residue_surjective r
    refine ⟨x, ?_⟩
    rw [residueFieldMap_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      valuation_lt_one_iff] at hr
    exact hr

section Trace

variable {K N : Type*} [Field K] [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  {V : ValuationSubring K} [HenselianLocalRing V] {B : ValuationSubring N}
  (hB : B.comap (algebraMap K N) = V)

/-- There is an element of the residue field of `N` whose trace for the action of the Galois group
modulo the ramification group is `1`. -/
theorem exists_sum_residueAutHom_eq_one [PerfectField (ResidueField V)]
    [Fintype ((N ≃ₐ[K] N) ⧸ B.ramificationGroup K)] :
    ∃ z : ResidueField B, ∑ t : (N ≃ₐ[K] N) ⧸ B.ramificationGroup K,
      residueAutHom hB t.out z = 1 := by
  let _ : Algebra (ResidueField V) (ResidueField B) := (residueFieldMap hB).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hB
  have := normal_residueField hB
  have : IsGalois (ResidueField V) (ResidueField B) := ⟨⟩
  have hnormal : (B.ramificationGroup K).Normal := ramificationGroup_normal hB
  let R := B.ramificationGroup K
  have hker : R ≤ (residueAutHom hB).ker := by
    rw [ker_residueAutHom]
    exact ramificationGroup_le_inertiaGroup B K
  let q : (N ≃ₐ[K] N) ⧸ R →* (ResidueField B ≃ₐ[ResidueField V] ResidueField B) :=
    QuotientGroup.lift R (residueAutHom hB) hker
  have hq (t : (N ≃ₐ[K] N) ⧸ R) : residueAutHom hB t.out = q t := by
    conv_rhs => rw [← QuotientGroup.out_eq' t]
    rfl
  have hqs : Function.Surjective q := fun τ => by
    obtain ⟨σ, rfl⟩ := residueAutHom_surjective hB τ
    exact ⟨QuotientGroup.mk σ, rfl⟩
  -- the order of the kernel of `q` is not divisible by the characteristic
  have hm : ((Nat.card q.ker : ℕ) : ResidueField V) ≠ 0 := by
    rcases ringExpChar_cases (ResidueField V) with ⟨_, h0⟩ | ⟨hp, hchar⟩
    · exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
    · rw [Ne, CharP.cast_eq_zero_iff (ResidueField V) (ringExpChar (ResidueField V))]
      intro hdvd
      have : Fact (ringExpChar (ResidueField V)).Prime := ⟨hp⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' _ hdvd
      obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (x : (N ≃ₐ[K] N) ⧸ R)
      have h1 : σ ∈ B.inertiaGroup (N ≃ₐ[K] N) := by
        rw [← ker_residueAutHom hB, MonoidHom.mem_ker]
        exact (congrArg q hσ).trans x.2
      have h2 : σ ^ ringExpChar (ResidueField V) ∈ R := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hσ, ← Subgroup.coe_pow, ← hx,
          pow_orderOf_eq_one, Subgroup.coe_one]
      obtain ⟨k, hk⟩ := isPGroup_ramificationGroup hB ⟨_, h2⟩
      have h3 : σ ∈ R := mem_ramificationGroup_of_pow_eq_one hB h1 (k := k + 1) (by
        rw [pow_succ', pow_mul]
        exact congrArg Subtype.val hk)
      have h4 : x = 1 := Subtype.ext (by
        rw [← hσ, Subgroup.coe_one, QuotientGroup.eq_one_iff]
        exact h3)
      rw [h4, orderOf_one] at hx
      exact hp.one_lt.ne hx
  obtain ⟨z, hz⟩ := Algebra.trace_surjective (ResidueField V) (ResidueField B)
    ((Nat.card q.ker : ℕ) : ResidueField V)⁻¹
  classical
  have hfib (τ : ResidueField B ≃ₐ[ResidueField V] ResidueField B) :
      (Finset.univ.filter fun t => q t = τ).card = Nat.card q.ker := by
    rw [MonoidHom.card_fiber_eq_of_mem_range q (hqs τ) ⟨1, map_one q⟩, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  refine ⟨z, ?_⟩
  calc ∑ t : (N ≃ₐ[K] N) ⧸ R, residueAutHom hB t.out z
      = ∑ t : (N ≃ₐ[K] N) ⧸ R, q t z := Finset.sum_congr rfl fun t _ => by rw [hq]
    _ = ∑ τ : ResidueField B ≃ₐ[ResidueField V] ResidueField B, Nat.card q.ker • τ z := by
        rw [Finset.sum_comp (fun τ : ResidueField B ≃ₐ[ResidueField V] ResidueField B => τ z) q,
          Finset.image_univ_of_surjective hqs]
        exact Finset.sum_congr rfl fun τ _ => by rw [hfib]
    _ = 1 := by
        rw [← Finset.smul_sum, ← trace_eq_sum_automorphisms, hz, nsmul_eq_mul, ← map_natCast
          (algebraMap (ResidueField V) (ResidueField B)), ← map_mul, mul_inv_cancel₀ hm, map_one]

end Trace

/-- Over a perfect field every finite extension `N` lies in a finite Galois extension in which a
given polynomial over `N` splits. -/
theorem exists_isGalois_splits {K N : Type u} [Field K] [PerfectField K] [Field N] [Algebra K N]
    [FiniteDimensional K N] (f : Polynomial N) :
    ∃ (N₂ : Type u) (_ : Field N₂) (_ : Algebra K N₂) (_ : Algebra N N₂),
      IsScalarTower K N N₂ ∧ FiniteDimensional K N₂ ∧ IsGalois K N₂ ∧
        (f.map (algebraMap N N₂)).Splits := by
  let L := f.SplittingField
  have : FiniteDimensional K L := FiniteDimensional.trans K N L
  let Ω := AlgebraicClosure L
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  let N₂ := IntermediateField.normalClosure K L Ω
  let _ : Algebra N N₂ := ((algebraMap L N₂).comp (algebraMap N L)).toAlgebra
  refine ⟨N₂, inferInstance, inferInstance, inferInstance, ?_, inferInstance, ⟨⟩, ?_⟩
  · refine IsScalarTower.of_algebraMap_eq fun x => ?_
    change _ = algebraMap L N₂ (algebraMap N L (algebraMap K N x))
    rw [← IsScalarTower.algebraMap_apply K N L, ← IsScalarTower.algebraMap_apply K L N₂]
  · have h := (Polynomial.SplittingField.splits f).map (algebraMap L N₂)
    rwa [Polynomial.map_map] at h

/-- If `r ^ n - r` lies in a valuation ring for some `n > 1`, then `r` lies in the valuation
ring. -/
theorem mem_of_pow_sub_mem {L : Type*} [Field L] {B : ValuationSubring L} {n : ℕ} (hn : 1 < n)
    {r : L} (h : r ^ n - r ∈ B) : r ∈ B := by
  by_contra hr
  rw [← valuation_le_one_iff, not_le] at hr
  have h1 : B.valuation r < B.valuation (r ^ n) := by
    rw [map_pow]
    exact lt_self_pow₀ hr hn
  rw [← valuation_le_one_iff, Valuation.map_sub_eq_of_lt_left _ h1] at h
  exact absurd (hr.trans h1) (not_lt.2 h)

/-- **A subgroup of the Galois group that generates everything together with the ramification
group.** -/
theorem exists_subgroup_sup_ramificationGroup_eq_top {K N : Type u} [Field K] [PerfectField K]
    [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N] {V : ValuationSubring K}
    [HenselianLocalRing V] {B : ValuationSubring N} (hB : B.comap (algebraMap K N) = V) {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField V) p] [PerfectField (ResidueField V)]
    (hR : B.ramificationGroup K ≠ ⊥)
    (hcomm : ∀ a ∈ B.ramificationGroup K, ∀ b ∈ B.ramificationGroup K, a * b = b * a)
    (hexp : ∀ a ∈ B.ramificationGroup K, a ^ p = 1) :
    ∃ (N₂ : Type u) (_ : Field N₂) (_ : Algebra K N₂) (_ : FiniteDimensional K N₂)
      (_ : IsGalois K N₂) (Y : Subgroup (N₂ ≃ₐ[K] N₂)),
      Y ≠ ⊤ ∧ Y ⊔ (V.algebraicExtension N₂).ramificationGroup K = ⊤ := by
  classical
  let W := B.ramificationGroup K
  have hW : W.Normal := ramificationGroup_normal hB
  let _ : Fintype ((N ≃ₐ[K] N) ⧸ W) := Fintype.ofFinite _
  have : CharP (ResidueField B) p :=
    charP_of_injective_ringHom (residueFieldMap hB).injective p
  -- the action on the residue field of `N`
  let _ : Algebra (ResidueField V) (ResidueField B) := (residueFieldMap hB).toAlgebra
  let α : (N ≃ₐ[K] N) →* (ResidueField B ≃+* ResidueField B) :=
    { toFun := fun σ => (residueAutHom hB σ).toRingEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun σ τ => by rw [map_mul]; rfl }
  have hα : ∀ w ∈ W, α w = 1 := fun w hw => by
    have h1 : residueAutHom hB w = 1 := by
      rw [← MonoidHom.mem_ker, ker_residueAutHom]
      exact ramificationGroup_le_inertiaGroup B K hw
    change (residueAutHom hB w).toRingEquiv = 1
    rw [h1]
    rfl
  obtain ⟨z, hz⟩ := exists_sum_residueAutHom_eq_one hB
  have hz' : ∑ t : (N ≃ₐ[K] N) ⧸ W, α t.out z = 1 := by
    rw [← hz]
    rfl
  obtain ⟨c, e, h1, h2, h3⟩ := P0086.Tame.exists_crossedHom W p α hα hz'
  -- an extension of `N` in which the equations are solvable
  have hfin : Finite (Additive W →+ ZMod p) := Finite.of_injective
    (fun χ : Additive W →+ ZMod p => (χ : Additive W → ZMod p)) DFunLike.coe_injective
  let _ : Fintype (Additive W →+ ZMod p) := Fintype.ofFinite _
  choose a ha using fun χ => residue_surjective (R := B) (e χ)
  let f (χ : Additive W →+ ZMod p) : Polynomial N :=
    Polynomial.X ^ p - Polynomial.X - Polynomial.C (a χ : N)
  obtain ⟨N₂, _, _, _, _, _, _, hsplit⟩ := exists_isGalois_splits (K := K) (∏ χ, f χ)
  let B₂ := V.algebraicExtension N₂
  have hB₂ : B₂.comap (algebraMap K N₂) = V := V.comap_algebraicExtension
  have hBB₂ : B₂.comap (algebraMap N N₂) = B := by
    have h4 : (B₂.comap (algebraMap N N₂)).comap (algebraMap K N) = V := by
      rw [comap_comap, ← IsScalarTower.algebraMap_eq, hB₂]
    rw [(V.eq_algebraicExtension_iff).2 h4, (V.eq_algebraicExtension_iff).2 hB]
  let _ : Algebra (ResidueField V) (ResidueField B₂) := (residueFieldMap hB₂).toAlgebra
  let α₂ : (N₂ ≃ₐ[K] N₂) →* (ResidueField B₂ ≃+* ResidueField B₂) :=
    { toFun := fun σ => (residueAutHom hB₂ σ).toRingEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun σ τ => by rw [map_mul]; rfl }
  have hα₂ : ∀ r ∈ B₂.ramificationGroup K, α₂ r = 1 := fun r hr => by
    have h4 : residueAutHom hB₂ r = 1 := by
      rw [← MonoidHom.mem_ker, ker_residueAutHom]
      exact ramificationGroup_le_inertiaGroup B₂ K hr
    change (residueAutHom hB₂ r).toRingEquiv = 1
    rw [h4]
    rfl
  have hαi (σ : N₂ ≃ₐ[K] N₂) (x : ResidueField B) :
      α₂ σ (residueFieldMap hBB₂ x) =
        residueFieldMap hBB₂ (α (AlgEquiv.restrictNormalHom N σ) x) := by
    obtain ⟨b, rfl⟩ := residue_surjective x
    refine congrArg (residue B₂) (Subtype.ext ?_)
    exact (AlgEquiv.restrictNormal_commutes σ N (b : N)).symm
  have hp : p.Prime := Fact.out
  have hdeg (χ) : (f χ).Monic ∧ (f χ).natDegree = p := by
    have h4 : (Polynomial.X + Polynomial.C (a χ : N)).natDegree < p := by
      rw [Polynomial.natDegree_X_add_C]
      exact hp.one_lt
    have h5 : f χ = Polynomial.X ^ p - (Polynomial.X + Polynomial.C (a χ : N)) := by
      rw [← sub_sub]
    rw [h5]
    exact ⟨Polynomial.monic_X_pow_sub (Polynomial.degree_le_natDegree.trans_lt
      (by exact_mod_cast h4)),
      by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rwa [Polynomial.natDegree_X_pow]), Polynomial.natDegree_X_pow]⟩
  have hroot (χ) : ∃ x : ResidueField B₂, x ^ p - x = residueFieldMap hBB₂ (e χ) := by
    -- a root of the polynomial, and its residue
    have hdvd : (f χ).map (algebraMap N N₂) ∣ (∏ χ, f χ).map (algebraMap N N₂) :=
      Polynomial.map_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ χ))
    have hne : (∏ χ, f χ).map (algebraMap N N₂) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap N N₂).injective).2
        (Finset.prod_ne_zero_iff.2 fun χ _ => (hdeg χ).1.ne_zero)
    obtain ⟨r, hr⟩ := (hsplit.of_dvd hne hdvd).exists_eval_eq_zero (by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (hdeg χ).1.ne_zero, (hdeg χ).2]
      exact_mod_cast hp.ne_zero)
    have hr' : r ^ p - r = algebraMap N N₂ (a χ) := by
      simpa [f, sub_eq_zero] using hr
    have hrB : r ∈ B₂ := mem_of_pow_sub_mem hp.one_lt (by
      rw [hr']
      change (a χ : N) ∈ B₂.comap (algebraMap N N₂)
      rw [hBB₂]
      exact (a χ).2)
    refine ⟨residue B₂ ⟨r, hrB⟩, ?_⟩
    rw [← ha, residueFieldMap_residue, ← map_pow, ← map_sub]
    exact congrArg (residue B₂) (Subtype.ext hr')
  obtain ⟨Y, hY, hYR⟩ := P0086.Tame.exists_subgroup_sup_eq_top W p α hcomm hexp hR h1 h2 h3
    (AlgEquiv.restrictNormalHom N : (N₂ ≃ₐ[K] N₂) →* (N ≃ₐ[K] N)) (residueFieldMap hBB₂) α₂
    hαi hroot (B₂.ramificationGroup K) hα₂
    (by rw [map_restrictNormalHom_ramificationGroup hB₂ N, hBB₂])
  exact ⟨N₂, inferInstance, inferInstance, inferInstance, inferInstance, Y, hY, hYR⟩

/-- A power of the prime `p` can be divided out, too. -/
theorem exists_pow_pow_eq {K : Type*} [Field K] {V : ValuationSubring K} {p : ℕ}
    (h : ∀ γ : V.ValueGroup, ∃ δ : V.ValueGroup, δ ^ p = γ) (n : ℕ) (γ : V.ValueGroup) :
    ∃ δ : V.ValueGroup, δ ^ p ^ n = γ := by
  induction n generalizing γ with
  | zero => exact ⟨γ, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    obtain ⟨δ, rfl⟩ := h γ
    obtain ⟨ε, rfl⟩ := ih δ
    exact ⟨ε, by rw [pow_succ, pow_mul]⟩

/-- A purely inseparable extension is immediate if the value group is `p`-divisible and the residue
field is perfect. -/
theorem isImmediate_of_isPurelyInseparable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable K L] {V : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = V) {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (h : V.IsPerfectDivisible) : V.IsImmediate W := by
  have hres : CharP (ResidueField V) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out]
    have h0 : ((p : ℕ) : V) = 0 := Subtype.ext (CharP.cast_eq_zero K p)
    rw [← map_natCast (residue V), h0, map_zero]
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨h1, h2⟩ := h p Fact.out hres
  have : ExpChar K p := .prime Fact.out
  have : ExpChar L p := .prime Fact.out
  have : ExpChar (ResidueField V) p := .prime Fact.out
  refine ⟨hW, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨n, x, hx⟩ := IsPurelyInseparable.pow_mem K p y
    obtain ⟨δ, hδ⟩ := exists_pow_pow_eq h1 n (V.valuation x)
    obtain ⟨x', rfl⟩ := V.valuation_surjective δ
    refine ⟨x', (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.out.ne_zero)).1 ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, ← hx, valuation_algebraMap_eq_iff hW, map_pow, hδ]
  · obtain ⟨n, x, hx⟩ := IsPurelyInseparable.pow_mem K p y
    have hxV : x ∈ V := by
      rw [← hW, mem_comap, hx]
      exact pow_mem hy _
    have := PerfectField.toPerfectRing (K := ResidueField V) p
    obtain ⟨r, hr⟩ := (iterateFrobeniusEquiv (ResidueField V) p n).surjective (residue V ⟨x, hxV⟩)
    obtain ⟨x', rfl⟩ := residue_surjective r
    refine ⟨x', ?_⟩
    rw [iterateFrobeniusEquiv_def, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      valuation_lt_one_iff] at hr
    have h3 : V.valuation ((x' : K) ^ p ^ n - x) < 1 := hr
    rw [← map_one V.valuation, ← valuation_algebraMap_lt_iff hW, map_one, map_one, map_sub, hx,
      map_pow, ← sub_pow_char_pow, map_pow] at h3
    rw [Valuation.map_sub_swap]
    exact (pow_lt_one_iff_of_nonneg zero_le (pow_ne_zero n hp.out.ne_zero)).1 h3

/-- An algebraically maximal field with a `p`-divisible value group and a perfect residue field of
characteristic `p` is perfect. -/
theorem IsAlgebraicallyMaximal.perfectField_field {K : Type u} [Field K] {V : ValuationSubring K}
    [HenselianLocalRing V] (h : V.IsPerfectDivisible) (hV : V.IsAlgebraicallyMaximal) :
    PerfectField K := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp' | rfl
  · have : Fact p.Prime := ⟨hp'⟩
    have : ExpChar K p := .prime hp'
    let L := perfectClosure K (AlgebraicClosure K)
    have hsurj : Function.Surjective (algebraMap K L) := hV L (V.algebraicExtension L)
      (isImmediate_of_isPurelyInseparable V.comap_algebraicExtension (p := p) h)
    have hfrob : Function.Surjective (frobenius K p) := fun a => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a) hp'.pos
      have hrL : r ∈ perfectClosure K (AlgebraicClosure K) :=
        (mem_perfectClosure_iff_pow_mem p).2 ⟨1, a, by rw [pow_one, hr]⟩
      obtain ⟨b, hb⟩ := hsurj ⟨r, hrL⟩
      refine ⟨b, (algebraMap K (AlgebraicClosure K)).injective ?_⟩
      have hb' : algebraMap K (AlgebraicClosure K) b = r := congrArg Subtype.val hb
      rw [frobenius_def, map_pow, hb', hr]
    have := PerfectRing.ofSurjective K p hfrob
    exact PerfectRing.toPerfectField K p
  · have := CharP.charP_to_charZero K
    infer_instance

/-- **Algebraically maximal valued fields are defectless**, if the value group is `p`-divisible and
the residue field is perfect of characteristic `p`. -/
theorem IsAlgebraicallyMaximal.isDefectless {K : Type u} [Field K] {V : ValuationSubring K}
    [HenselianLocalRing V] (h : V.IsPerfectDivisible) (hV : V.IsAlgebraicallyMaximal) :
    V.IsDefectless := by
  rw [isDefectless_iff_henselianDefect_eq_one]
  intro L _ _ _
  have := h.perfectField
  have := hV.perfectField_field h
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField V)
  rcases CharP.char_is_prime_or_zero (ResidueField V) p with hp' | rfl
  swap
  · have := CharP.charP_to_charZero (ResidueField V)
    exact henselianDefect_eq_one_of_charZero _
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨N, _, _, _, _, _, _, -⟩ := exists_isGalois_splits (K := K) (1 : Polynomial L)
  let B := V.algebraicExtension N
  have hB : B.comap (algebraMap K N) = V := V.comap_algebraicExtension
  -- it is enough that the ramification group of `N` is trivial
  by_cases hR : B.ramificationGroup K = ⊥
  · have hBL : B.comap (algebraMap L N) = V.algebraicExtension L :=
      (V.eq_algebraicExtension_iff).2 (by rw [comap_comap, ← IsScalarTower.algebraMap_eq, hB])
    have := FiniteDimensional.right K L N
    have h1 := henselianDefect_tower V.comap_algebraicExtension hBL hB
    rw [henselianDefect_eq_card_ramificationGroup hB h, hR, Subgroup.card_bot] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1.symm
  exfalso
  have hn : (B.ramificationGroup K).Normal := ramificationGroup_normal hB
  have hpg : IsPGroup p (B.ramificationGroup K) := by
    have h1 := isPGroup_ramificationGroup hB
    rwa [ringExpChar.eq (ResidueField V) p] at h1
  obtain ⟨D, hD, hDR, hcomm, hexp⟩ := P0086.Tame.exists_normal_lt_of_isPGroup hpg hR
  let E := IntermediateField.fixedField D
  let C := B.comap (algebraMap E N)
  have hC : C.comap (algebraMap K E) = V := comap_intermediateField hB E
  have hmap : (B.ramificationGroup K).map (AlgEquiv.restrictNormalHom E) =
    C.ramificationGroup K := map_restrictNormalHom_ramificationGroup hB E
  have hker (σ : N ≃ₐ[K] N) : AlgEquiv.restrictNormalHom E σ = 1 ↔ σ ∈ D := by
    have h1 : E.fixingSubgroup = D := IntermediateField.fixingSubgroup_fixedField D
    refine Iff.trans ?_ (h1 ▸ Iff.rfl : σ ∈ E.fixingSubgroup ↔ σ ∈ D)
    rw [IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.ext_iff]
    constructor
    · intro h2 x hx
      have h3 := congrArg (algebraMap E N) (h2 ⟨x, hx⟩)
      exact (AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩).symm.trans h3
    · intro h2 x
      refine (algebraMap E N).injective ?_
      exact (AlgEquiv.restrictNormal_commutes σ E x).trans (h2 x x.2)
  have hne : C.ramificationGroup K ≠ ⊥ := by
    rw [← hmap, Ne, Subgroup.map_eq_bot_iff]
    intro hle
    exact hDR.not_ge fun σ hσ => (hker σ).1 (hle hσ)
  have hcomm' : ∀ a ∈ C.ramificationGroup K, ∀ b ∈ C.ramificationGroup K, a * b = b * a := by
    rw [← hmap]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 := (hker _).2 (hcomm a ha b hb)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hexp' : ∀ a ∈ C.ramificationGroup K, a ^ p = 1 := by
    rw [← hmap]
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow]
    exact (hker _).2 (hexp a ha)
  obtain ⟨N₂, _, _, _, _, Y, hY, hYR⟩ := exists_subgroup_sup_ramificationGroup_eq_top (p := p) hC
    hne hcomm' hexp'
  -- the fixed field of `Y` is a proper immediate extension of `K`
  have hB₂ : (V.algebraicExtension N₂).comap (algebraMap K N₂) = V := V.comap_algebraicExtension
  let E₂ := IntermediateField.fixedField Y
  have hE₂ := comap_intermediateField hB₂ E₂
  have hd := (henselianDefect_fixedField_eq_finrank_iff hB₂ h Y).2 hYR
  have h1 := finrank_eq_henselianDefect_mul hE₂
  rw [hd, mul_assoc] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := E₂))
    ((mul_one _).trans h1)
  have himm : V.IsImmediate ((V.algebraicExtension N₂).comap (algebraMap E₂ N₂)) :=
    (isImmediate_iff hE₂).2 (mul_eq_one.1 h2.symm)
  have hsurj : Function.Surjective (algebraMap K E₂) := hV E₂ _ himm
  refine hY ((Subgroup.eq_top_iff' Y).2 fun σ => ?_)
  rw [← IntermediateField.fixingSubgroup_fixedField Y, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨a, ha⟩ := hsurj ⟨x, hx⟩
  have h3 : algebraMap K N₂ a = x := congrArg Subtype.val ha
  rw [← h3, σ.commutes]

end ValuationSubring
