module

public import Formalized.P0117.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Basic
import Formalized.P0117.Constants
import Formalized.P0117.Frame
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-!
# P0117: a chart without stable prime ideals

Let `D` be a vector field of the special form `P0117.Frame` on the field `F`, and let `A₀` be a
finitely generated algebra with field of fractions `F`. We show that there is an element `g ≠ 0` of
`A₀` such that `D` is a vector field without zeros on the smooth algebra `A₀[1/g]`, and such that
the zero ideal is the only prime ideal of `A₀[1/g]` that is stable under `D`
(`P0117.Frame.exists_chart`). The algebra `A₀[1/g]` is the subalgebra
`Algebra.adjoin k (A₀ ∪ {g⁻¹})` of `F`.

The proof needs that a certain algebra `k[t, s, θ, 1/g₀]` has only finitely many prime ideals other
than zero that are stable under `D`. This is a hypothesis here.
-/

@[expose] public section

open Filter

namespace P0117

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Restriction of derivations to subalgebras -/

section Restrict

variable {D : Derivation k F F} {A : Subalgebra k F}

/-- A derivation of `F` that maps the subalgebra `A` to itself restricts to a derivation of `A`. -/
theorem exists_restrict (h : ∀ f ∈ A, D f ∈ A) : ∃ DA : Derivation k A A, ∀ f, (DA f : F) = D f :=
  ⟨Derivation.mk'
    { toFun := fun f => ⟨D f, h f f.2⟩
      map_add' := fun f g => Subtype.ext (map_add D (f : F) g)
      map_smul' := fun c f => Subtype.ext (D.map_smul c (f : F)) }
    fun f g => Subtype.ext (D.leibniz (f : F) g), fun _ => rfl⟩

theorem apply_mem_of_mem_adjoin {S : Set F} (hS : S ⊆ A) (h : ∀ x ∈ S, D x ∈ A) {x : F}
    (hx : x ∈ Algebra.adjoin k S) : D x ∈ A := by
  have hSA : Algebra.adjoin k S ≤ A := Algebra.adjoin_le hS
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem A
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy hx' hy' =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (hSA hx) hy') (mul_mem (hSA hy) hx')

theorem apply_inv_mem {x : F} (hx : x⁻¹ ∈ A) (h : D x ∈ A) : D x⁻¹ ∈ A := by
  rw [D.leibniz_inv, smul_eq_mul, neg_mul]
  exact neg_mem (mul_mem (pow_mem hx 2) h)

end Restrict

/-! ### The algebra `A₀[1/g]` -/

/-- Every element of `A₀[1/g]` is of the form `a / gⁿ` with `a` in `A₀`. -/
theorem exists_pow_mul_mem {A₀ : Subalgebra k F} {g : F} (hg : g ∈ A₀) (hg0 : g ≠ 0) {S : Set F}
    (hS : S ⊆ A₀) {x : F} (hx : x ∈ Algebra.adjoin k (S ∪ {g⁻¹})) : ∃ n : ℕ, g ^ n * x ∈ A₀ := by
  refine (eventually_pow_mul_mem hg ?_ hx).exists
  rintro y (hy | rfl)
  · exact .of_forall fun e => mul_mem (pow_mem hg e) (hS hy)
  · refine eventually_pow_mul_mem_of_pow_mul_mem hg 1 ?_
    rw [pow_one, mul_inv_cancel₀ hg0]
    exact one_mem _

/-- A finitely generated domain over a perfect field becomes smooth after the inversion of a
suitable element `f ≠ 0`, or of any multiple of `f`. -/
theorem exists_smooth_of_isLocalization_away [PerfectField k] (A : Type*) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ f : A, f ≠ 0 ∧ ∀ g : A, f ∣ g → ∀ (B : Type*) [CommRing B] [Algebra A B] [Algebra k B]
      [IsScalarTower k A B] [IsLocalization.Away g B], Algebra.Smooth k B := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsLocalization.AtPrime (FractionRing A) (⊥ : Ideal A) := by
    rw [IsLocalization.AtPrime, Ideal.primeCompl_bot]
    infer_instance
  have : Algebra.EssFiniteType A (FractionRing A) := .of_isLocalization _ (nonZeroDivisors A)
  have : Algebra.EssFiniteType k (FractionRing A) := .comp k A _
  have : Algebra.IsSmoothAt k (⊥ : Ideal A) :=
    Algebra.FormallySmooth.of_equiv ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl
      (FractionRing A) (Localization.AtPrime (⊥ : Ideal A))).restrictScalars k)
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A)
  refine ⟨f, hf, fun g hfg B _ _ _ _ _ => ?_⟩
  have : Algebra.Smooth k (Localization.Away g) := by
    rw [← Algebra.basicOpen_subset_smoothLocus_iff_smooth] at hsm ⊢
    refine Set.Subset.trans ?_ hsm
    obtain ⟨h, rfl⟩ := hfg
    exact PrimeSpectrum.basicOpen_mul_le_left f h
  exact Algebra.Smooth.of_equiv
    ((IsLocalization.algEquiv (.powers g) (Localization.Away g) B).restrictScalars k)

/-- Let `A₀` be a finitely generated subalgebra of the field `F`. There is an element `f ≠ 0` of
`A₀` such that `A₀[1/g]` is smooth for all multiples `g ≠ 0` of `f`. -/
theorem exists_smooth_adjoin [PerfectField k] {A₀ : Subalgebra k F} (hfg : A₀.FG) :
    ∃ f ∈ A₀, f ≠ 0 ∧ ∀ g ∈ A₀, g ≠ 0 → (∃ h ∈ A₀, g = f * h) →
      Algebra.Smooth k (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})) := by
  have : Algebra.FiniteType k A₀ := A₀.fg_iff_finiteType.1 hfg
  obtain ⟨f, hf, h⟩ := exists_smooth_of_isLocalization_away (k := k) A₀
  refine ⟨f, f.2, fun h0 => hf (Subtype.ext h0), fun g hg hg0 ⟨h', hh', hgh⟩ => ?_⟩
  have hle : A₀ ≤ Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹}) := fun x hx =>
    Algebra.subset_adjoin (Or.inl hx)
  have hgi : g⁻¹ ∈ Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹}) := Algebra.subset_adjoin (Or.inr rfl)
  let : Algebra A₀ (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower k A₀ (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.Away (⟨g, hg⟩ : A₀) (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})) := by
    refine ⟨?_, fun x => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (isUnit_iff_exists_inv.2 ⟨⟨g⁻¹, hgi⟩, Subtype.ext (mul_inv_cancel₀ hg0)⟩).pow n
    · obtain ⟨n, hn⟩ := exists_pow_mul_mem hg hg0 subset_rfl x.2
      exact ⟨⟨⟨_, hn⟩, ⟨_, n, rfl⟩⟩, Subtype.ext (mul_comm _ _)⟩
    · have h1 : (x : F) = y := congrArg (Subtype.val (p := (· ∈ Algebra.adjoin k _))) hxy
      rw [Subtype.ext h1]
  exact h ⟨g, hg⟩ ⟨⟨h', hh'⟩, Subtype.ext hgh⟩ _

/-! ### The chart -/

section Chart

variable {D : Derivation k F F}

theorem Frame.D_t_ne_zero (fr : Frame D) : D fr.t ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := fr.mem_range_of_D_eq_zero _ h
  refine fr.algebraicIndependent.transcendental 0 ?_
  change IsAlgebraic k fr.t
  rw [← hc]
  exact isAlgebraic_algebraMap c

/-- **A chart without stable prime ideals.** Let `D` be a vector field of the special form, and let
`A₀` be a finitely generated algebra that contains `t`, `s` and `θ` and agrees with `k[t, s, θ]` up
to powers of the polynomial `q` in `t` and `s`. Suppose that the algebras `k[t, s, θ, 1/g₀]` have
only finitely many prime ideals other than zero that are stable under the multiple `w` of `D` with
`w t = 1`. Then there is an element `g ≠ 0` of `A₀` such that

* `D` maps `A₀[1/g]` to itself and has no zero there,
* `A₀[1/g]` is smooth, and
* the zero ideal is the only prime ideal of `A₀[1/g]` that is stable under `D`. -/
theorem Frame.exists_chart [CharZero k] (fr : Frame D) {A₀ : Subalgebra k F} (hfg : A₀.FG)
    (ht : fr.t ∈ A₀) (hs : fr.s ∈ A₀) (hθ : fr.θ ∈ A₀) {q : F}
    (hq : q ∈ Algebra.adjoin k {fr.t, fr.s}) (hq0 : q ≠ 0)
    (hA₀ : ∀ a ∈ A₀, ∃ n : ℕ, q ^ n * a ∈ Algebra.adjoin k {fr.t, fr.s, fr.θ})
    (hfin : ∀ g₀ ∈ Algebra.adjoin k {fr.t, fr.s}, g₀ ≠ 0 →
      ∀ w : Derivation k (Algebra.adjoin k {fr.t, fr.s, fr.θ, g₀⁻¹})
        (Algebra.adjoin k {fr.t, fr.s, fr.θ, g₀⁻¹}), (∀ f, (w f : F) = (D fr.t)⁻¹ * D f) →
        {P : Ideal (Algebra.adjoin k {fr.t, fr.s, fr.θ, g₀⁻¹}) |
          P.IsPrime ∧ P ≠ ⊥ ∧ ∀ f ∈ P, w f ∈ P}.Finite) :
    ∃ g ∈ A₀, g ≠ 0 ∧
      ∃ DA : Derivation k (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹}))
        (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})),
        (∀ f, (DA f : F) = D f) ∧ (∃ f, IsUnit (DA f)) ∧
        Algebra.Smooth k (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})) ∧
        ∀ P : Ideal (Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹})), P.IsPrime →
          (∀ f ∈ P, DA f ∈ P) → P = ⊥ := by
  have hDt0 := fr.D_t_ne_zero
  have hDt := fr.D_t
  have hD := fr.D_adjoin
  have ht0 := fr.t_ne_zero
  have hs0 := fr.s_ne_zero
  generalize fr.t = t at *
  generalize fr.s = s at *
  generalize fr.θ = θ at *
  -- the numerator `d` of `D t`
  obtain ⟨d, hd, hDt⟩ : ∃ d ∈ Algebra.adjoin k {t, s}, D t * s ^ fr.M = t * d := by
    refine ⟨_, ?_, hDt⟩
    have h := AlgHom.mem_range_self (MvPolynomial.aeval ![t, s] : _ →ₐ[k] F) fr.p
    rwa [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Set.singleton_union] at h
  generalize fr.M = M at *
  have hd0 : d ≠ 0 := fun h => by
    rw [h, mul_zero] at hDt
    exact mul_ne_zero hDt0 (pow_ne_zero _ hs0) hDt
  -- the algebra `B = k[t, s, θ]`
  have htB : t ∈ Algebra.adjoin k {t, s, θ} := Algebra.subset_adjoin (Or.inl rfl)
  have hsB : s ∈ Algebra.adjoin k {t, s, θ} := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hθB : θ ∈ Algebra.adjoin k {t, s, θ} := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have hRB : Algebra.adjoin k {t, s} ≤ Algebra.adjoin k {t, s, θ} := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    exacts [htB, hsB]
  have hBA₀ : Algebra.adjoin k {t, s, θ} ≤ A₀ := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl)
    exacts [ht, hs, hθ]
  -- the algebra `A₁ = B[1/g₀]` with `g₀ = q t s d`
  have htR : t ∈ Algebra.adjoin k {t, s} := Algebra.subset_adjoin (Or.inl rfl)
  have hsR : s ∈ Algebra.adjoin k {t, s} := Algebra.subset_adjoin (Or.inr rfl)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = q * t * s * d := ⟨_, rfl⟩
  have hg₀R : g₀ ∈ Algebra.adjoin k {t, s} :=
    hg₀ ▸ mul_mem (mul_mem (mul_mem hq htR) hsR) hd
  have hg₀0 : g₀ ≠ 0 := hg₀ ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 ht0) hs0) hd0
  replace hfin := hfin g₀ hg₀R hg₀0
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = Algebra.adjoin k {t, s, θ, g₀⁻¹} := ⟨_, rfl⟩
  rw [← hA₁] at hfin
  have hg₀A₁ : g₀⁻¹ ∈ A₁ := hA₁ ▸ Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl)))
  have hBA₁ : Algebra.adjoin k {t, s, θ} ≤ A₁ := by
    rw [hA₁]
    refine Algebra.adjoin_mono ?_
    rintro _ (rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  have hinv {x y : F} (hy : y ∈ Algebra.adjoin k {t, s}) (hy0 : y ≠ 0) (h : g₀ = x * y) :
      x⁻¹ ∈ A₁ := by
    have h1 : x⁻¹ = g₀⁻¹ * y := by rw [h, mul_inv, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    rw [h1]
    exact mul_mem hg₀A₁ (hBA₁ (hRB hy))
  have hqi : q⁻¹ ∈ A₁ := hinv (mul_mem (mul_mem htR hsR) hd)
    (mul_ne_zero (mul_ne_zero ht0 hs0) hd0) (by rw [hg₀]; ring)
  have hti : t⁻¹ ∈ A₁ := hinv (mul_mem (mul_mem hq hsR) hd)
    (mul_ne_zero (mul_ne_zero hq0 hs0) hd0) (by rw [hg₀]; ring)
  have hsi : s⁻¹ ∈ A₁ := hinv (mul_mem (mul_mem hq htR) hd)
    (mul_ne_zero (mul_ne_zero hq0 ht0) hd0) (by rw [hg₀]; ring)
  have hdi : d⁻¹ ∈ A₁ := hinv (mul_mem (mul_mem hq htR) hsR)
    (mul_ne_zero (mul_ne_zero hq0 ht0) hs0) (by rw [hg₀]; ring)
  -- `D` maps `A₁` to itself, and `D t` is a unit of `A₁`
  have hDB (β : F) (hβ : β ∈ Algebra.adjoin k {t, s, θ}) : D β ∈ A₁ := by
    obtain ⟨β', hβ', h⟩ := hD β hβ
    rw [(eq_mul_inv_iff_mul_eq₀ (pow_ne_zero M hs0)).2 h, ← inv_pow]
    exact mul_mem (mul_mem (hBA₁ htB) (hBA₁ hβ')) (pow_mem hsi _)
  have hDA₁ (f : F) (hf : f ∈ A₁) : D f ∈ A₁ := by
    rw [hA₁] at hf
    refine apply_mem_of_mem_adjoin (hA₁ ▸ Algebra.subset_adjoin) ?_ hf
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [hDB _ htB, hDB _ hsB, hDB _ hθB, apply_inv_mem hg₀A₁ (hDB _ (hRB hg₀R))]
  have hDti : (D t)⁻¹ ∈ A₁ := by
    have h1 : (D t)⁻¹ = s ^ M * t⁻¹ * d⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← mul_assoc, ← mul_assoc, hDt]
      field_simp
    rw [h1]
    exact mul_mem (mul_mem (pow_mem (hBA₁ hsB) _) hti) hdi
  have hA₀A₁ : A₀ ≤ A₁ := fun a ha => by
    obtain ⟨n, hn⟩ := hA₀ a ha
    have h1 : a = q⁻¹ ^ n * (q ^ n * a) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_mul]
    rw [h1]
    exact mul_mem (pow_mem hqi _) (hBA₁ hn)
  obtain ⟨w, hw⟩ := exists_restrict (D := (D t)⁻¹ • D) (A := A₁)
    fun f hf => mul_mem hDti (hDA₁ f hf)
  replace hfin := hfin w hw
  -- an element `π` of all stable prime ideals of `A₁`
  obtain ⟨π, hπ, hπ0, hπP⟩ : ∃ π ∈ A₀, π ≠ 0 ∧ ∀ P : Ideal A₁, P.IsPrime → P ≠ ⊥ →
      (∀ f ∈ P, w f ∈ P) → ∀ h : π ∈ A₁, ⟨π, h⟩ ∈ P := by
    have h1 : ∏ P ∈ hfin.toFinset, P ≠ ⊥ :=
      Finset.prod_ne_zero_iff.2 fun P hP => (hfin.mem_toFinset.1 hP).2.1
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g₀ ^ n * (x : F) ∈ Algebra.adjoin k {t, s, θ} := by
      refine exists_pow_mul_mem (hRB hg₀R) hg₀0 (S := {t, s, θ}) Algebra.subset_adjoin ?_
      have h2 : ({t, s, θ} ∪ {g₀⁻¹} : Set F) = {t, s, θ, g₀⁻¹} := by
        rw [Set.insert_union, Set.insert_union, Set.singleton_union]
      rw [h2, ← hA₁]
      exact x.2
    refine ⟨_, hBA₀ hn, mul_ne_zero (pow_ne_zero _ hg₀0) fun h => hx0 (Subtype.ext h),
      fun P hP hP0 hPw h => ?_⟩
    have h2 : x ∈ P :=
      Ideal.le_of_dvd (Finset.dvd_prod_of_mem id (hfin.mem_toFinset.2 ⟨hP, hP0, hPw⟩)) hx
    exact P.mul_mem_left ⟨g₀ ^ n, pow_mem (hBA₁ (hRB hg₀R)) n⟩ h2
  -- the element `g`
  obtain ⟨g₂, hg₂, hg₂0, hsmooth⟩ := exists_smooth_adjoin hfg
  have hg₀A₀ : g₀ ∈ A₀ := hBA₀ (hRB hg₀R)
  obtain ⟨g, hg⟩ : ∃ g, g = g₂ * (g₀ * π) := ⟨_, rfl⟩
  have hgA₀ : g ∈ A₀ := hg ▸ mul_mem hg₂ (mul_mem hg₀A₀ hπ)
  have hg0 : g ≠ 0 := hg ▸ mul_ne_zero hg₂0 (mul_ne_zero hg₀0 hπ0)
  have hsm := hsmooth g hgA₀ hg0 ⟨_, mul_mem hg₀A₀ hπ, hg⟩
  refine ⟨g, hgA₀, hg0, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Algebra.adjoin k ((A₀ : Set F) ∪ {g⁻¹}) := ⟨_, rfl⟩
  rw [← hA] at hsm ⊢
  have hA₀A : A₀ ≤ A := fun x hx => hA ▸ Algebra.subset_adjoin (Or.inl hx)
  have hgA : g⁻¹ ∈ A := hA ▸ Algebra.subset_adjoin (Or.inr rfl)
  have hinvA {x y : F} (hy : y ∈ A₀) (hy0 : y ≠ 0) (h : g = x * y) : x⁻¹ ∈ A := by
    have h1 : x⁻¹ = g⁻¹ * y := by rw [h, mul_inv, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    rw [h1]
    exact mul_mem hgA (hA₀A hy)
  have hg₀A : g₀⁻¹ ∈ A := hinvA (mul_mem hg₂ hπ) (mul_ne_zero hg₂0 hπ0) (by rw [hg]; ring)
  have hπA : π⁻¹ ∈ A := hinvA (mul_mem hg₂ hg₀A₀) (mul_ne_zero hg₂0 hg₀0) (by rw [hg]; ring)
  have hA₁A : A₁ ≤ A := by
    rw [hA₁]
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [hA₀A ht, hA₀A hs, hA₀A hθ, hg₀A]
  have hDA (f : F) (hf : f ∈ A) : D f ∈ A := by
    rw [hA] at hf
    refine apply_mem_of_mem_adjoin (hA ▸ Algebra.subset_adjoin) ?_ hf
    rintro f (hf | rfl)
    · exact hA₁A (hDA₁ f (hA₀A₁ hf))
    · exact apply_inv_mem hgA (hA₁A (hDA₁ g (hA₀A₁ hgA₀)))
  obtain ⟨DA, hDA'⟩ := exists_restrict hDA
  refine ⟨DA, hDA', ⟨⟨t, hA₀A ht⟩, isUnit_iff_exists_inv.2 ⟨⟨(D t)⁻¹, hA₁A hDti⟩,
    Subtype.ext ?_⟩⟩, hsm, fun P hP hPD => ?_⟩
  · change (DA ⟨t, hA₀A ht⟩ : F) * (D t)⁻¹ = 1
    rw [hDA']
    exact mul_inv_cancel₀ hDt0
  · by_contra hP0
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g ^ n * (x : F) ∈ A₀ :=
      exists_pow_mul_mem hgA₀ hg0 subset_rfl (hA ▸ x.2)
    have h1 : (⟨π, hA₀A₁ hπ⟩ : A₁) ∈ P.comap (Subalgebra.inclusion hA₁A) := by
      refine hπP _ (hP.comap _) (fun h => ?_) (fun f hf => ?_) _
      · have h2 : (⟨g ^ n * (x : F), hA₀A₁ hn⟩ : A₁) ∈ P.comap (Subalgebra.inclusion hA₁A) :=
          P.mul_mem_left ⟨g ^ n, pow_mem (hA₀A hgA₀) n⟩ hx
        rw [h, Ideal.mem_bot] at h2
        exact mul_ne_zero (pow_ne_zero n hg0) (fun h => hx0 (Subtype.ext h))
          (congrArg Subtype.val h2)
      · have h2 : Subalgebra.inclusion hA₁A (w f) =
            ⟨(D t)⁻¹, hA₁A hDti⟩ * DA (Subalgebra.inclusion hA₁A f) := by
          refine Subtype.ext ((hw f).trans ?_)
          change (D t)⁻¹ * D f = (D t)⁻¹ * (DA (Subalgebra.inclusion hA₁A f) : F)
          rw [hDA']
          rfl
        exact Ideal.mem_comap.2 (h2 ▸ P.mul_mem_left _ (hPD _ hf))
    refine hP.ne_top (P.eq_top_iff_one.2 ?_)
    have h3 : (1 : A) = ⟨π⁻¹, hπA⟩ * Subalgebra.inclusion hA₁A ⟨π, hA₀A₁ hπ⟩ :=
      Subtype.ext (inv_mul_cancel₀ hπ0).symm
    rw [h3]
    exact P.mul_mem_left _ h1

end Chart

end P0117
