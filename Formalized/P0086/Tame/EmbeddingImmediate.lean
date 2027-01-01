module

public import Formalized.P0086.Tame.Extend
public import Formalized.P0086.Tame.ImmediateGerm
public import Formalized.P0086.Tame.Saturation

/-!
# P0086: extending homomorphisms to immediate extensions

Let `(A, V)` be a tame field with an Artin–Schreier finite residue field, and let `K` be a
relatively algebraically closed subfield of `A` such that `A` is an immediate extension of `K`. Let
`(U, W)` be a tame field that is sufficiently saturated as a structure for the language of valued
fields, and let `r : A → U` be a sort map. We show that every homomorphism `h : K → U` that follows
`r` extends to a homomorphism from `A` to `U` that follows `r`
(`P0086.Tame.exists_ringHom_follows_of_immediate`).

## The proof

By saturation it is enough to extend `h` to one further element `x` of `A`. The element `x` has no
best approximation in `K`. So there is an ultrafilter `D` on `K` such that the germ `c` of the
identity is closer to `x` than all elements of `K`. The relative algebraic closure `C` of `K(c)` in
the ultrapower of `K` is tame, and the value of `x - c` is independent of the values of `C`.
Therefore the homomorphism on `C` that is induced by `h` extends to finitely many elements that are
algebraic over `C(x)`. This gives finitely many elements in an ultrapower of `U`, and by saturation
a homomorphism on the relative algebraic closure of `K(x)`.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language IntermediateField IsLocalRing TauCeti
  ValuationSubring

universe u w

namespace P0086.Tame

/-! ### Preparations -/

/-- The condition `IsArtinSchreierFinite` is invariant under isomorphisms. -/
theorem IsArtinSchreierFinite.of_ringEquiv {k₁ k₂ : Type u} [Field k₁] [Field k₂] (e : k₁ ≃+* k₂)
    (h : IsArtinSchreierFinite k₁) : IsArtinSchreierFinite k₂ := by
  intro l _ _ _ p _ _
  let _ : Algebra k₁ k₂ := (e : k₁ →+* k₂).toAlgebra
  let _ : Algebra k₁ l := ((algebraMap k₂ l).comp (e : k₁ →+* k₂)).toAlgebra
  have : IsScalarTower k₁ k₂ l := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite k₁ k₂ :=
    Module.Finite.of_surjective (Algebra.linearMap k₁ k₂) e.surjective
  have : FiniteDimensional k₁ l := Module.Finite.trans k₂ l
  exact h l p

section Subfield

variable {A : Type u} [Field A] {V : ValuationSubring A} {K : Subfield A}

/-- If `A` is an immediate extension of `K`, then the residue fields are equal. -/
theorem residueFieldMap_surjective (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K,
    V.valuation (y - k) < V.valuation y) :
    Function.Surjective (residueFieldMap (rfl : V.comap (algebraMap K A) = _)) := by
  intro ρ
  obtain ⟨a, rfl⟩ := residue_surjective ρ
  rcases eq_or_ne (a : A) 0 with ha | ha
  · exact ⟨0, by rw [map_zero, show a = 0 from Subtype.ext ha, map_zero]⟩
  obtain ⟨k, hkK, hk⟩ := happ a ha
  have hk1 := hk.trans_le (V.valuation_le_one a)
  have hkV : k ∈ V := by
    have h1 := V.toSubring.sub_mem a.2 ((V.valuation_le_one_iff _).1 hk1.le)
    rwa [sub_sub_cancel] at h1
  refine ⟨residue _ ⟨⟨k, hkK⟩, hkV⟩, ?_⟩
  rw [residueFieldMap_residue, eq_comm, residue_eq_residue_iff]
  exact hk1

/-- A relatively algebraically closed subfield `K` of a tame field `A` is tame if `A` is an
immediate extension of `K`. -/
theorem _root_.ValuationSubring.IsTame.of_forall_exists_mem (hV : V.IsTame)
    (hK : ∀ y, IsAlgebraic K y → y ∈ K)
    (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K, V.valuation (y - k) < V.valuation y) :
    (V.comap (algebraMap K A)).IsTame :=
  hV.of_isIntegral_residueField rfl (fun y hy => ⟨⟨y, hK y hy⟩, rfl⟩)
    (RingHom.isIntegral_of_surjective _ (residueFieldMap_surjective happ))

/-- If `x` has no best approximation in `K`, then there is an ultrafilter on `K` such that almost
all elements of `K` are closer to `x` than any given element of `K`. -/
theorem exists_ultrafilter_valuation_sub_lt {x : A}
    (hx : ∀ a : K, ∃ a' : K, V.valuation (x - a') < V.valuation (x - a)) :
    ∃ D : Ultrafilter K, ∀ a : K, ∀ᶠ n : K in (D : Filter K),
      V.valuation (x - n) < V.valuation (x - a) := by
  let S (a : K) : Set K := {n | V.valuation (x - n) < V.valuation (x - a)}
  have hdir : Directed (· ≥ ·) fun a => 𝓟 (S a) := by
    intro a b
    rcases le_total (V.valuation (x - a)) (V.valuation (x - b)) with h | h
    · exact ⟨a, le_rfl, principal_mono.2 fun n hn => hn.trans_le h⟩
    · exact ⟨b, principal_mono.2 fun n hn => hn.trans_le h, le_rfl⟩
  have hne : (⨅ a, 𝓟 (S a)).NeBot :=
    iInf_neBot_of_directed hdir fun a => principal_neBot_iff.2 (hx a)
  exact ⟨Ultrafilter.of (⨅ a, 𝓟 (S a)), fun a =>
    (Ultrafilter.of_le _).trans (iInf_le _ a) (mem_principal_self (S a))⟩

/-- An element outside of `K` has no best approximation in `K`, if `A` is an immediate extension of
`K`. -/
theorem exists_valuation_sub_lt_of_notMem (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K,
    V.valuation (y - k) < V.valuation y) {x : A} (hx : x ∉ K) (a : K) :
    ∃ a' : K, V.valuation (x - a') < V.valuation (x - a) := by
  obtain ⟨k, hkK, hk⟩ := happ (x - a) (sub_ne_zero.2 fun h => hx (h ▸ a.2))
  exact ⟨a + ⟨k, hkK⟩, by rwa [Subfield.coe_add, ← sub_sub]⟩

end Subfield

/-! ### Adding one element -/

section Step

variable {A : Type u} {U : Type w} [Field A] [Field U] {V : ValuationSubring A}
  {W : ValuationSubring U} {κ : Cardinal.{w}} {r : A → U}

/-- The ultrapower of a tame field is henselian. This version allows different universes. -/
theorem _root_.ValuationSubring.IsTame.henselianLocalRing_germ (hW : W.IsTame) {ι : Type*}
    (D : Ultrafilter ι) : HenselianLocalRing (W.germ D) :=
  (isTame_iff_hasMinima.1 hW).1.germ.isAlgebraicallyMaximal.henselianLocalRing

/-- **Finitely many elements.** Let `K` be a tame subfield of `L` such that `L` is an immediate
extension of `K`, and let `x` be an element of `L` that is not in `K`. Then the homomorphism `h` on
`K` extends to finitely many elements that are algebraic over `K(x)`, with values in an ultrapower
of `U`. -/
theorem exists_follows_germ {L : Type u} [Field L] {V : ValuationSubring L} {r : L → U}
    (hV : V.IsTame) (hW : W.IsTame) (hr : IsSortMap V W r) {K : Subfield L}
    (hK : (V.comap (algebraMap K L)).IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField (V.comap (algebraMap K L))))
    (happ : ∀ y : L, y ≠ 0 → ∃ k ∈ K, V.valuation (y - k) < V.valuation y) {h : K →+* U}
    (hh : Follows V W r (algebraMap K L) h) {x : L} (hx : x ∉ K) {D : Ultrafilter K}
    (hD : ∀ a : K, ∀ᶠ n : K in (D : Filter K), V.valuation (x - n) < V.valuation (x - a))
    {w : Set L} (hw : w.Finite) (halg : ∀ y ∈ w, IsAlgebraic K⟮x⟯ y) :
    ∃ (E : Type u) (_ : Field E) (left : E →+* (D : Filter K).Germ L)
      (right : E →+* (D : Filter K).Germ U),
        (∀ y ∈ w, ∃ e, left e = Germ.constRingHom L (D : Filter K) y) ∧
        (∀ c : K, ∃ e, left e = Germ.constRingHom L (D : Filter K) c ∧
          right e = Germ.constRingHom U (D : Filter K) (h c)) ∧
        Follows (V.germ D) (W.germ D) (Germ.map r) left right := by
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V.comap (algebraMap K L) = V₀ := ⟨_, rfl⟩
  rw [hV₀] at hK hAF
  have hlt {a b : K} : V₀.valuation a < V₀.valuation b ↔ V.valuation (a : L) < V.valuation b :=
    (valuation_algebraMap_lt_iff hV₀).symm
  let incl := (algebraMap K L).mapGerm (D : Filter K)
  have hincl : (V.germ D).comap incl = V₀.germ D := by
    rw [germ_comap_mapGerm, hV₀]
  -- the germ of the identity has no best approximation in `K`
  let c : (D : Filter K).Germ K := ((fun n => n : K → K) : (D : Filter K).Germ K)
  have hdist (a : K) : ∀ᶠ n : K in (D : Filter K),
      V.valuation ((n : L) - a) = V.valuation (x - a) := by
    filter_upwards [hD a] with n hn
    rw [show (n : L) - a = (x - a) - (x - n) by ring]
    exact Valuation.map_sub_eq_of_lt_left _ hn
  have hc (a : K) : ∃ a' : K, (V₀.germ D).valuation (c - algebraMap K _ a') <
      (V₀.germ D).valuation (c - algebraMap K _ a) := by
    obtain ⟨a', ha'⟩ := exists_valuation_sub_lt_of_notMem happ hx a
    refine ⟨a', (V₀.valuation_germ_lt_iff (f := fun n => n - a') (g := fun n => n - a)).2 ?_⟩
    filter_upwards [hdist a, hdist a'] with n h1 h2
    rw [hlt, Subfield.coe_sub, Subfield.coe_sub, h1, h2]
    exact ha'
  -- the relative algebraic closure of `K(c)`
  let C := algebraicClosure K⟮c⟯ ((D : Filter K).Germ K)
  have hC : ((V₀.germ D).comap (algebraMap C _)).IsTame := hK.of_isAlgebraic_germ hAF hc
  let i : C →+* (D : Filter K).Germ L := incl.comp (algebraMap C _)
  have hi : (V.germ D).comap i = (V₀.germ D).comap (algebraMap C _) := by
    rw [← ValuationSubring.comap_comap, hincl]
  have hiK (k : K) : i (algebraMap K C k) = Germ.constRingHom L (D : Filter K) (k : L) :=
    RingHom.mapGerm_coe _ _ _
  rw [← hi] at hC
  obtain ⟨hhC, hdC, hpC⟩ := isTame_iff.1 hC
  have := hpC.perfectField
  have := hV.henselianLocalRing_germ D
  have := hW.henselianLocalRing_germ D
  have hval (y : C) (hy : y ≠ 0) : ∃ k : K, (V.germ D).valuation (i y) =
      (V.germ D).valuation (Germ.constRingHom L (D : Filter K) (k : L)) := by
    obtain ⟨k, hk⟩ := exists_valuation_sub_lt_germ hK hc (mem_algebraicClosure_iff.1 y.2)
      fun h => hy (Subtype.ext h)
    refine ⟨k, ?_⟩
    have h1 := Valuation.map_eq_of_sub_lt (V₀.germ D).valuation
      (by rwa [Valuation.map_sub_swap])
    rw [← hiK]
    exact ((valuation_comap_eq_iff _ incl).1 (by rw [hincl]; exact h1)).symm
  have hvalL (a : L) : ∃ k : K, V.valuation a = V.valuation (k : L) := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, rfl⟩
    obtain ⟨k, hkK, hk⟩ := happ a ha
    exact ⟨⟨k, hkK⟩, (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])).symm⟩
  -- the values of `C` are closed under division
  have hpure (y : (D : Filter K).Germ L) (n : ℕ) (c' : C) (hn : n ≠ 0)
      (hy : (V.germ D).valuation (y ^ n) = (V.germ D).valuation (i c')) :
      ∃ c'' : C, (V.germ D).valuation y = (V.germ D).valuation (i c'') := by
    rcases eq_or_ne c' 0 with rfl | hc'
    · rw [map_zero, map_zero, (V.germ D).valuation.zero_iff] at hy
      exact ⟨0, by rw [eq_zero_of_pow_eq_zero hy, map_zero i]⟩
    obtain ⟨k, hk⟩ := hval c' hc'
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_pow_eq hn (hy.trans hk)
    obtain ⟨k', hk'⟩ := hvalL a
    refine ⟨algebraMap K C k', ?_⟩
    rw [hiK, ha]
    exact (valuation_comap_eq_iff _ (Germ.constRingHom L (D : Filter K))).1
      (by rwa [germ_comap_constRingHom])
  -- the value of `x - c` is independent of the values of `C`
  let s : Unit → (D : Filter K).Germ L := fun _ =>
    ((fun n => x - n : K → L) : (D : Filter K).Germ L)
  have hs : IsValueIndependent (V.germ D) i s := by
    refine ⟨fun _ h0 => ?_, fun T j hj n m c' hn hc' heq => ?_⟩
    · obtain ⟨n, hn⟩ := (Germ.coe_eq.1 h0).exists
      exact hx (sub_eq_zero.1 hn ▸ n.2)
    · obtain rfl : T = ∅ :=
        Finset.eq_empty_of_forall_notMem fun k hk => hj (Subsingleton.elim k j ▸ hk)
      obtain ⟨k, hk⟩ := hval c' hc'
      rw [Finset.prod_empty, mul_one, hk] at heq
      have h1 : ∀ᶠ m : K in (D : Filter K), V.valuation (x - m) ^ n = V.valuation (k : L) := by
        have h2 := (V.valuation_germ_le_iff (D := D) (f := fun m : K => (x - m) ^ n)
          (g := fun _ => (k : L))).1 heq.le
        have h3 := (V.valuation_germ_le_iff (D := D) (f := fun _ => (k : L))
          (g := fun m : K => (x - m) ^ n)).1 heq.ge
        filter_upwards [h2, h3] with m h2 h3
        rw [← map_zpow₀]
        exact le_antisymm h2 h3
      obtain ⟨m₀, hm₀⟩ := h1.exists
      obtain ⟨m, hm, hm'⟩ := (h1.and (hD m₀)).exists
      exact hm'.ne ((zpow_left_inj₀ zero_le zero_le hn).1 (hm.trans hm₀.symm))
  let u : Empty → (D : Filter K).Germ L := fun j => j.elim
  have hu : IsResidueIndependent (V.germ D) i u := ⟨fun j => j.elim, fun T j => j.elim⟩
  have hh' : Follows (V.germ D) (W.germ D) (Germ.map r) i
      ((h.mapGerm (D : Filter K)).comp (algebraMap C _)) := (hh.germ D).comp (algebraMap C _)
  have halg' : ∀ z ∈ Germ.constRingHom L (D : Filter K) '' w, IsAlgebraic (Subfield.closure
      (Set.range i ∪ s '' (Finset.univ : Finset Unit) ∪ u '' (∅ : Finset Empty))) z := by
    rintro _ ⟨y, hy, rfl⟩
    set N := Subfield.closure
      (Set.range i ∪ s '' (Finset.univ : Finset Unit) ∪ u '' (∅ : Finset Empty))
    have hiN (c' : C) : i c' ∈ N := Subfield.subset_closure (Or.inl (Or.inl ⟨c', rfl⟩))
    let N₀ := (N.comap (Germ.constRingHom L (D : Filter K))).toIntermediateField (K := K)
      fun k => by
        rw [Subfield.mem_comap]
        exact hiK k ▸ hiN _
    have hxN : K⟮x⟯ ≤ N₀ := by
      refine adjoin_simple_le_iff.2 ?_
      have hcC : c ∈ C := mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨c, mem_adjoin_simple_self K c⟩ : K⟮c⟯))
      have h1 : Germ.constRingHom L (D : Filter K) x = s () + i ⟨c, hcC⟩ := by
        have h2 : i ⟨c, hcC⟩ = ((fun n => n : K → L) : (D : Filter K).Germ L) :=
          RingHom.mapGerm_coe _ _ _
        rw [h2]
        exact Germ.coe_eq.2 (Eventually.of_forall fun n => (sub_add_cancel x (n : L)).symm)
      have h3 : Germ.constRingHom L (D : Filter K) x ∈ N := by
        rw [h1]
        exact add_mem (Subfield.subset_closure (Or.inl (Or.inr ⟨(), by simp, rfl⟩))) (hiN _)
      exact h3
    let f : K⟮x⟯ →+* N := ((Germ.constRingHom L (D : Filter K)).comp
      (algebraMap K⟮x⟯ L)).codRestrict N fun z => hxN z.2
    exact (halg y hy).ringHom_of_comp_eq f (Germ.constRingHom L (D : Filter K)) f.injective rfl
  obtain ⟨E, _, a, left, right, h1, h2, h3, h4⟩ := exists_follows_of_isAlgebraic (hr.germ D) hh' hdC
    hpure hs hu Finset.univ ∅ (hw.image _) halg'
  refine ⟨E, inferInstance, left, right, fun y hy => h3 ⟨y, hy, rfl⟩,
    fun k => ⟨a (algebraMap K C k), ?_, ?_⟩, h4⟩
  · exact (RingHom.congr_fun h1 _).trans (hiK k)
  · exact (RingHom.congr_fun h2 _).trans (RingHom.mapGerm_coe _ _ _)

/-- The residue fields of `A` and `K` are isomorphic if `A` is an immediate extension of `K`. -/
theorem IsArtinSchreierFinite.of_forall_exists_mem {K : Subfield A}
    (hAF : IsArtinSchreierFinite (ResidueField V))
    (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K, V.valuation (y - k) < V.valuation y) :
    IsArtinSchreierFinite (ResidueField (V.comap (algebraMap K A))) :=
  hAF.of_ringEquiv (RingEquiv.ofBijective _
    ⟨(residueFieldMap (rfl : V.comap (algebraMap K A) = _)).injective,
      residueFieldMap_surjective happ⟩).symm

/-- **Adding one element.** -/
theorem exists_follows_insert (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) (hA : lift.{w} #A < lift.{u} κ) (hV : V.IsTame) (hW : W.IsTame)
    (hr : IsSortMap V W r) (hAF : IsArtinSchreierFinite (ResidueField V)) {K : Subfield A}
    (hK : ∀ y, IsAlgebraic K y → y ∈ K)
    (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K, V.valuation (y - k) < V.valuation y) {h : K →+* U}
    (hh : Follows V W r (algebraMap K A) h) (x : A) :
    ∃ (K' : Subfield A) (hKK' : K ≤ K') (h' : K' →+* U), x ∈ K' ∧
      (∀ y, IsAlgebraic K' y → y ∈ K') ∧ (∀ k : K, h' ⟨k, hKK' k.2⟩ = h k) ∧
        Follows V W r (algebraMap K' A) h' := by
  by_cases hx : x ∈ K
  · exact ⟨K, le_rfl, h, hx, hK, fun _ => rfl, hh⟩
  -- the relative algebraic closure of `K(x)`
  let L := (algebraicClosure K⟮x⟯ A).toSubfield
  have hKL : K ≤ L := fun k hk => mem_algebraicClosure_iff.2
    (isAlgebraic_algebraMap (algebraMap K K⟮x⟯ ⟨k, hk⟩))
  have hxL : x ∈ L := mem_algebraicClosure_iff.2
    (isAlgebraic_algebraMap (⟨x, mem_adjoin_simple_self K x⟩ : K⟮x⟯))
  have hL (y : A) (hy : IsAlgebraic L y) : y ∈ L :=
    mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars K⟮x⟯
      (S := algebraicClosure K⟮x⟯ A) hy)
  have happL (y : A) (hy : y ≠ 0) : ∃ k ∈ L, V.valuation (y - k) < V.valuation y := by
    obtain ⟨k, hkK, hk⟩ := happ y hy
    exact ⟨k, hKL hkK, hk⟩
  -- the field `K` as a subfield of `L`
  let K₁ : Subfield L := K.comap (algebraMap L A)
  let V₁ := V.comap (algebraMap L A)
  have hV₁ : V₁.IsTame := hV.of_forall_exists_mem hL happL
  have hAF₁ : IsArtinSchreierFinite (ResidueField V₁) := hAF.of_forall_exists_mem happL
  have hr₁ : IsSortMap V₁ W (r ∘ algebraMap L A) := hr.comp_algebraMap rfl
  have happ₁ (y : L) (hy : y ≠ 0) : ∃ k ∈ K₁, V₁.valuation (y - k) < V₁.valuation y := by
    obtain ⟨k, hkK, hk⟩ := happ y fun h => hy (Subtype.ext h)
    refine ⟨⟨k, hKL hkK⟩, hkK, ?_⟩
    rw [← valuation_algebraMap_lt_iff (rfl : V.comap (algebraMap L A) = V₁), map_sub]
    exact hk
  have hK₁ (y : L) (hy : IsAlgebraic K₁ y) : y ∈ K₁ := by
    refine hK (y : A) (isAlgebraic_mono (N := K₁.map (algebraMap L A)) ?_
      ((isAlgebraic_comap_iff (algebraMap L A) rfl).2 hy))
    rintro _ ⟨k, hk, rfl⟩
    exact hk
  let j : K₁ →+* K := ((algebraMap L A).comp (algebraMap K₁ L)).codRestrict K fun k => k.2
  let h₁ : K₁ →+* U := h.comp j
  have hh₁ : Follows V₁ W (r ∘ algebraMap L A) (algebraMap K₁ L) h₁ := by
    refine (follows_comp_algebraMap_iff rfl).2 ?_
    exact hh.comp j
  have hx₁ : (⟨x, hxL⟩ : L) ∉ K₁ := hx
  obtain ⟨D, hD⟩ := exists_ultrafilter_valuation_sub_lt
    (exists_valuation_sub_lt_of_notMem happ₁ hx₁)
  -- elements of `L` are algebraic over `K₁(x)`
  have halg (y : L) : IsAlgebraic K₁⟮(⟨x, hxL⟩ : L)⟯ y := by
    let N := K₁⟮(⟨x, hxL⟩ : L)⟯.toSubfield.map (algebraMap L A)
    have h1 : K⟮x⟯ ≤ N.toIntermediateField (K := K) fun k =>
        ⟨algebraMap K₁ L ⟨⟨k, hKL k.2⟩, k.2⟩, K₁⟮(⟨x, hxL⟩ : L)⟯.algebraMap_mem _, rfl⟩ :=
      adjoin_simple_le_iff.2 ⟨⟨x, hxL⟩, mem_adjoin_simple_self K₁ _, rfl⟩
    have h2 : IsAlgebraic N (y : A) := isAlgebraic_mono (N := K⟮x⟯.toSubfield) h1
      (mem_algebraicClosure_iff.1 y.2)
    exact (isAlgebraic_comap_iff (algebraMap L A) (N := K₁⟮(⟨x, hxL⟩ : L)⟯.toSubfield) rfl).1 h2
  obtain ⟨g, hg, hgf⟩ := exists_ringHom_follows (L := L) hU hκ
    (lift_mk_lt_of_injective (algebraMap L A).injective hA) (i := algebraMap K₁ L) (h₀ := h₁)
    (D := D) (V := V₁) (r := r ∘ algebraMap L A) fun w => by
      obtain ⟨E, _, left, right, h1, h2, h3⟩ := exists_follows_germ hV₁ hW hr₁
        (hV₁.of_forall_exists_mem hK₁ happ₁) (hAF₁.of_forall_exists_mem happ₁) happ₁ hh₁ hx₁ hD
          w.finite_toSet fun y _ => halg y
      exact ⟨E, inferInstance, left, right, h1, h2, h3⟩
  exact ⟨L, hKL, g, hxL, hL, fun k => hg ⟨⟨k, hKL k.2⟩, k.2⟩,
    (follows_comp_algebraMap_iff (i := RingHom.id L) rfl).1 hgf⟩

/-- **Adding finitely many elements.** -/
theorem exists_follows_finset (hU : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) (hA : lift.{w} #A < lift.{u} κ) (hV : V.IsTame) (hW : W.IsTame)
    (hr : IsSortMap V W r) (hAF : IsArtinSchreierFinite (ResidueField V)) {K : Subfield A}
    (hK : ∀ y, IsAlgebraic K y → y ∈ K)
    (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K, V.valuation (y - k) < V.valuation y) {h : K →+* U}
    (hh : Follows V W r (algebraMap K A) h) (w : Finset A) :
    ∃ (K' : Subfield A) (hKK' : K ≤ K') (h' : K' →+* U), (∀ x ∈ w, x ∈ K') ∧
      (∀ y, IsAlgebraic K' y → y ∈ K') ∧ (∀ k : K, h' ⟨k, hKK' k.2⟩ = h k) ∧
        Follows V W r (algebraMap K' A) h' := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨K, le_rfl, h, fun x hx => absurd hx (Finset.notMem_empty x), hK,
      fun _ => rfl, hh⟩
  | insert x w _ ih =>
    obtain ⟨K₁, hKK₁, h₁, hw, hK₁, hh₁, hf₁⟩ := ih
    obtain ⟨K₂, hK₁K₂, h₂, hx, hK₂, hh₂, hf₂⟩ := exists_follows_insert hU hκ hA hV hW hr hAF hK₁
      (fun y hy => (happ y hy).imp fun k hk => ⟨hKK₁ hk.1, hk.2⟩) hf₁ x
    refine ⟨K₂, hKK₁.trans hK₁K₂, h₂, fun y hy => ?_, hK₂,
      fun k => (hh₂ ⟨k, hKK₁ k.2⟩).trans (hh₁ k), hf₂⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [hx, hK₁K₂ (hw y hy)]

/-- Homomorphisms that follow a sort map, composed with the embeddings into ultrapowers. -/
theorem Follows.const {C : Type*} [Field C] {i : C →+* A} {h : C →+* U} (hh : Follows V W r i h)
    {ι : Type*} (D : Ultrafilter ι) :
    Follows (V.germ D) (W.germ D) (Germ.map r) ((Germ.constRingHom A (D : Filter ι)).comp i)
      ((Germ.constRingHom U (D : Filter ι)).comp h) := by
  have h1 : (Germ.constRingHom A (D : Filter ι)).comp i =
      (i.mapGerm (D : Filter ι)).comp (Germ.constRingHom C (D : Filter ι)) :=
    RingHom.ext fun c => (RingHom.mapGerm_coe _ _ _).symm
  have h2 : (Germ.constRingHom U (D : Filter ι)).comp h =
      (h.mapGerm (D : Filter ι)).comp (Germ.constRingHom C (D : Filter ι)) :=
    RingHom.ext fun c => (RingHom.mapGerm_coe _ _ _).symm
  rw [h1, h2]
  exact (hh.germ D).comp _

/-- **The embedding theorem for immediate extensions.** Let `A` be a tame field with an
Artin–Schreier finite residue field, and let `K` be a relatively algebraically closed subfield such
that `A` is an immediate extension of `K`. Let `U` be a tame field that is `κ`-saturated for a
cardinal `κ` larger than the cardinality of `A`. Then every homomorphism from `K` to `U` that
follows the sort map `r` extends to a homomorphism from `A` to `U` that follows `r`. -/
theorem exists_ringHom_follows_of_immediate
    (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ ≤ κ)
    (hA : lift.{w} #A < lift.{u} κ) (hV : V.IsTame) (hW : W.IsTame) (hr : IsSortMap V W r)
    (hAF : IsArtinSchreierFinite (ResidueField V)) {K : Subfield A}
    (hK : ∀ y, IsAlgebraic K y → y ∈ K)
    (happ : ∀ y : A, y ≠ 0 → ∃ k ∈ K, V.valuation (y - k) < V.valuation y) {h : K →+* U}
    (hh : Follows V W r (algebraMap K A) h) :
    ∃ g : A →+* U, (∀ k : K, g k = h k) ∧ Follows V W r (RingHom.id A) g := by
  let D : Ultrafilter Unit := pure ()
  refine exists_ringHom_follows hU hκ hA (i := algebraMap K A) (h₀ := h) (D := D) fun w => ?_
  obtain ⟨K', hKK', h', hw, -, hh', hf'⟩ := exists_follows_finset hU hκ hA hV hW hr hAF hK happ hh w
  exact ⟨K', inferInstance, _, _, fun y hy => ⟨⟨y, hw y hy⟩, rfl⟩,
    fun k => ⟨⟨k, hKK' k.2⟩, rfl, congrArg (Germ.constRingHom U (D : Filter Unit)) (hh' k)⟩,
    hf'.const D⟩

end Step

end P0086.Tame
