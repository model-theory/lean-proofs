module

public import Formalized.P0048.Hypersurface
public import Formalized.P0048.OrderedAmalgam
import Formalized.P0048.RegularModel
import Formalized.P0089.PACExtension
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# P0048: points in regular extensions

Let `N` be a field that has points on hypersurfaces (`P0048.HasHypersurfacePoints`), for example a
pseudo real closed field. Let `L` be a regular extension of `N` such that every order of `N` extends
to `L`. Then every finitely generated subalgebra of `L` has a homomorphism to `N` over `N`
(`P0048.HasHypersurfacePoints.exists_algHom_of_isDomain`). In other words, a finite system of
polynomial equations and inequations over `N` that has a solution in `L` has one in `N`. This is
one half of the theorem of A. Prestel that characterizes the pseudo real closed fields as those
fields that are existentially closed in all such extensions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter MvPolynomial TensorProduct

universe u

namespace P0048

/-- The value of a polynomial at a point of an ultrapower. -/
theorem eval₂_germConst {ι : Type*} (l : Filter ι) {A : Type*} [CommRing A] {σ : Type*}
    (p : MvPolynomial σ A) (x : σ → ι → A) :
    eval₂ (germConst l A) (fun i => ((x i : ι → A) : l.Germ A)) p =
      ((fun t => eval (fun i => x i t) p : ι → A) : l.Germ A) := by
  have h₁ : (fun t => eval (fun i => x i t) p : ι → A) = eval₂ (Pi.constRingHom ι A) x p := by
    funext t
    have := eval₂_comp_left (Pi.evalRingHom (fun _ : ι => A) t) (Pi.constRingHom ι A) x p
    exact (this.trans (by rfl)).symm
  rw [h₁]
  exact (eval₂_comp_left (Germ.coeRingHom (R := A) l) (Pi.constRingHom ι A) x p).symm

/-- **Transfer between real closed fields.** A system `p = 0`, `r ≠ 0` over a real closed field that
has a solution in a larger real closed field has a solution. -/
theorem exists_zero_of_isRealClosed {R V : Type u} [Field R] [Field V] [IsRealClosed R]
    [IsRealClosed V] (v : R →+* V) {n : ℕ} (p r : MvPolynomial (Fin n) R) {x : Fin n → V}
    (hp : eval₂ v x p = 0) (hr : eval₂ v x r ≠ 0) :
    ∃ y : Fin n → R, eval y p = 0 ∧ eval y r ≠ 0 := by
  let := Ring.compatibleRingOfRing R
  let := Ring.compatibleRingOfRing V
  let j : R ↪ₑ[Language.ring] V := IsRealClosed.toRingElementaryEmbedding v
  obtain ⟨ι, D, y, w, hw, hwc, -⟩ := exists_ultrapower j
  have hcomp : w.comp v = germConst (D : Filter ι) R := RingHom.ext hwc
  have key : ∀ q : MvPolynomial (Fin n) R, w (eval₂ v x q) =
      ((fun t => eval (fun i => y t (x i)) q : ι → R) : (D : Filter ι).Germ R) := by
    intro q
    rw [eval₂_comp_left, hcomp, ← eval₂_germConst _ q fun i t => y t (x i)]
    exact congrArg (fun z => eval₂ _ z q) (funext fun i => hw (x i))
  have h₁ : ∀ᶠ t in (D : Filter ι), eval (fun i => y t (x i)) p = 0 := by
    have := key p
    rw [hp, map_zero] at this
    exact Germ.coe_eq.1 this.symm
  have h₂ : ¬ ∀ᶠ t in (D : Filter ι), eval (fun i => y t (x i)) r = 0 := fun h => by
    refine hr (w.injective ?_)
    rw [key r, map_zero]
    exact Germ.coe_eq.2 h
  obtain ⟨t, ht₁, ht₂⟩ := (h₁.and (Ultrafilter.eventually_not.2 h₂)).exists
  exact ⟨_, ht₁, ht₂⟩

/-- In characteristic `0` a polynomial without partial derivatives is constant. -/
theorem exists_pderiv_ne_zero {N : Type*} [Field N] [CharZero N] {n : ℕ}
    {f : MvPolynomial (Fin n) N} (hf : ∀ c, f ≠ C c) : ∃ i, pderiv i f ≠ 0 := by
  by_contra! h
  refine hf (f.coeff 0) (MvPolynomial.ext _ _ fun m => ?_)
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h0
    exact hm (Finsupp.ext h0)
  have h₁ : (pderiv i f).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; rfl
  rw [coeff_pderiv, tsub_add_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at h₁
  exact (mul_eq_zero.1 h₁).resolve_right (Nat.cast_add_one_ne_zero _)

/-- A polynomial does not divide its partial derivatives, except for those that are zero. -/
theorem not_dvd_pderiv {N : Type*} [Field N] {n : ℕ} {f : MvPolynomial (Fin n) N} {i : Fin n}
    (hi : pderiv i f ≠ 0) : ¬ f ∣ pderiv i f := by
  rintro ⟨c, hc⟩
  have hf : f ≠ 0 := by
    rintro rfl
    exact hi (map_zero _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hi (by rw [hc, mul_zero])
  have h₁ : f.totalDegree ≤ (pderiv i f).totalDegree := by
    rw [hc, totalDegree_mul_of_isDomain hf hc0]
    exact Nat.le_add_right _ _
  have h₂ : ∀ m ∈ (pderiv i f).support, (m.sum fun _ e => e) < f.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h₃ := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h₃
    exact h₃
  obtain ⟨m, hm⟩ := support_nonempty.2 hi
  exact h₁.not_gt ((Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (h₂ m hm))).2 h₂)

/-- The kernel of a homomorphism `N[Z₁, …, Zₙ] → F` is a principal ideal if the image contains a
transcendence basis of the field `F` with `n - 1` elements. -/
theorem exists_ker_eq_span {N F : Type u} [Field N] [Field F] [Algebra N F] {n : ℕ}
    (Φ : MvPolynomial (Fin n) N →ₐ[N] F) {s : Finset F}
    (hs : IsTranscendenceBasis N ((↑) : s → F)) (hsz : ∀ x ∈ s, x ∈ Φ.range)
    (hn : n = s.card + 1) : ∃ q : MvPolynomial (Fin n) N, q ≠ 0 ∧
      RingHom.ker (Φ : MvPolynomial (Fin n) N →+* F) = Ideal.span {q} := by
  subst hn
  set P := RingHom.ker (Φ : MvPolynomial (Fin (s.card + 1)) N →+* F)
  have hprime : P.IsPrime := RingHom.ker_isPrime _
  have hdom : IsDomain (MvPolynomial (Fin (s.card + 1)) N ⧸ P) :=
    (Ideal.Quotient.isDomain_iff_prime _).2 hprime
  -- The dimension of the image.
  have htr : Algebra.trdeg N (MvPolynomial (Fin (s.card + 1)) N ⧸ P) = s.card := by
    have hF : Algebra.trdeg N F = s.card := by
      rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset]
    refine le_antisymm (hF ▸ trdeg_le_of_injective (Ideal.kerLiftAlg Φ)
      (Ideal.kerLiftAlg_injective Φ)) ?_
    choose x hx using fun y : s => hsz y y.2
    have hx' : AlgebraicIndependent N fun y : s => Ideal.Quotient.mk P (x y) := by
      refine AlgebraicIndependent.of_comp (Ideal.kerLiftAlg Φ) ?_
      rw [show Ideal.kerLiftAlg Φ ∘ (fun y : s => Ideal.Quotient.mk P (x y)) = ((↑) : s → F) from
        funext hx]
      exact hs.1
    have := hx'.cardinalMk_le_trdeg
    rwa [Cardinal.mk_coe_finset] at this
  have hdim : ringKrullDim (MvPolynomial (Fin (s.card + 1)) N ⧸ P) = (s.card : ℕ∞) := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg N, htr, Cardinal.toNat_natCast]
    rfl
  have hheight : P.height = 1 := by
    have h := Ideal.height_add_ringKrullDim_quotient_of_finiteType N P
    rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h
    have h' : P.height + (s.card : ℕ∞) = 1 + (s.card : ℕ∞) := by
      rw [add_comm 1]
      exact_mod_cast h
    exact WithTop.add_right_cancel (ENat.natCast_ne_top _) h'
  obtain ⟨q, hq⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hheight).principal
  refine ⟨q, ?_, hq⟩
  rintro rfl
  refine P.ne_bot_of_height_eq_one hheight (hq.trans ?_)
  exact Ideal.span_singleton_eq_bot.2 rfl

/-- **Points in regular extensions.** Let `N` be a field that has points on hypersurfaces. Let `L`
be a regular extension of `N`, and suppose that all orders of `N` extend to `L`. Then every finitely
generated subalgebra of `L` has a homomorphism to `N`. The extension is *regular* if `L` stays a
domain when the scalars are extended to the algebraic closure of `N`. -/
theorem HasHypersurfacePoints.exists_algHom_of_isDomain {N L : Type u} [Field N] [Field L]
    [Algebra N L] (hN : HasHypersurfacePoints N) (hL : IsDomain (L ⊗[N] AlgebraicClosure N))
    (hord : ∀ (R : Type u) [Field R] [Algebra N R], IsRealClosed R → Algebra.IsAlgebraic N R →
      ∃ (V : Type u) (_ : Field V) (_ : IsRealClosed V) (ε : L →+* V),
        ∀ x : N, IsSquare (algebraMap N R x) → IsSquare (ε (algebraMap N L x)))
    (S : Finset L) : Nonempty (Algebra.adjoin N (S : Set L) →ₐ[N] N) := by
  classical
  -- The field that is generated by `S` is the function field of a hypersurface.
  let F := IntermediateField.adjoin N (S : Set L)
  have hfin : Algebra.EssFiniteType N F :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset S)
  have hF : IsDomain (F ⊗[N] AlgebraicClosure N) := by
    let φ := Algebra.TensorProduct.map F.val (AlgHom.id N (AlgebraicClosure N))
    have hφ : Function.Injective φ := by
      rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
        TensorProduct.AlgebraTensorModule.map_eq]
      exact Module.Flat.rTensor_preserves_injective_linearMap F.val.toLinearMap F.val.injective
    exact hφ.isDomain φ
  have hred : Algebra.IsGeometricallyReduced N F := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    have := (Algebra.TensorProduct.comm N (AlgebraicClosure N) F).toMulEquiv.isDomain
    infer_instance
  have hSF : ∀ x ∈ S, x ∈ F := fun x hx => IntermediateField.subset_adjoin N _ hx
  obtain ⟨s, w, hs, hSw⟩ := exists_adjoin_of_isGeometricallyReduced (N := N) (F := F)
    (S.attach.image fun x : {x // x ∈ S} => (⟨x.1, hSF x.1 x.2⟩ : F))
  let e : Fin (s.card + 1) ≃ Option s :=
    (finSuccEquiv s.card).trans (Equiv.optionCongr s.equivFin.symm)
  let z (i : Fin (s.card + 1)) : F := (e i).elim w (↑)
  have hz : Set.range z = insert w (s : Set F) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      change (e i).elim w (↑) ∈ _
      rcases e i with - | x
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ x.2
    · rintro (rfl | hy)
      · exact ⟨e.symm none, by simp [z]⟩
      · exact ⟨e.symm (some ⟨y, hy⟩), by simp [z]⟩
  let Φ : MvPolynomial (Fin (s.card + 1)) N →ₐ[N] F := aeval z
  have hΦ : Φ.range = Algebra.adjoin N (insert w (s : Set F)) := by
    rw [← hz, Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨q, hq0, hq⟩ := exists_ker_eq_span Φ hs (fun x hx => by
    rw [hΦ]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)) rfl
  have hker : ∀ p, Φ p = 0 ↔ q ∣ p := fun p => by
    rw [← Ideal.mem_span_singleton, ← hq]
    rfl
  -- The hypersurface is absolutely irreducible.
  have hprime : ((Ideal.span {q}).map
      (MvPolynomial.map (algebraMap N (AlgebraicClosure N)))).IsPrime := by
    rw [P0089.isPrime_map_iff, ← hq]
    let φ := Algebra.TensorProduct.map (Ideal.kerLiftAlg Φ) (AlgHom.id N (AlgebraicClosure N))
    have hφ : Function.Injective φ := by
      rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
        TensorProduct.AlgebraTensorModule.map_eq]
      exact Module.Flat.rTensor_preserves_injective_linearMap (Ideal.kerLiftAlg Φ).toLinearMap
        (Ideal.kerLiftAlg_injective Φ)
    exact hφ.isDomain φ
  -- It has nonsingular points in all real closures.
  have hreal : ∀ (R : Type u) [Field R] [Algebra N R], IsRealClosed R → Algebra.IsAlgebraic N R →
      ∃ x : Fin (s.card + 1) → R, aeval x q = 0 ∧ ∃ i, aeval x (pderiv i q) ≠ 0 := by
    intro R _ _ hRc hRa
    obtain ⟨V, _, _, ε, hε⟩ := hord R hRc hRa
    have : CharZero N := ((algebraMap N R).charZero_iff (algebraMap N R).injective).2 inferInstance
    obtain ⟨i, hi⟩ := exists_pderiv_ne_zero (f := q) fun c hc => by
      have h₁ : aeval z q = 0 := (hker q).2 dvd_rfl
      rw [hc, aeval_C, map_eq_zero] at h₁
      exact hq0 (by rw [hc, h₁, C_0])
    -- The real closure embeds into `V`.
    let P : TauCeti.OrderingSpace N := TauCeti.OrderingSpace.comap (algebraMap N R) default
    let := P.linearOrder
    have := P.isStrictOrderedRing_linearOrder
    have hsq : ∀ x : N, 0 ≤ x → IsSquare (algebraMap N R x) := fun x hx =>
      (TauCeti.OrderingSpace.mem_cone_iff_isSquare _).1
        (TauCeti.OrderingSpace.mem_comap_cone.1 (P.linearOrder_nonneg_iff.1 hx))
    have hclos : IsRealClosure N R := ⟨hRc, hRa, hsq _⟩
    let v : R →+* V := IsRealClosure.liftRingHom (K := N) (ε.comp (algebraMap N L))
      fun x hx => hε x (hsq x hx)
    have hv : v.comp (algebraMap N R) = ε.comp (algebraMap N L) :=
      IsRealClosure.liftRingHom_comp_algebraMap _ _
    have hval : ∀ p : MvPolynomial (Fin (s.card + 1)) N,
        eval₂ v (fun i => ε (z i)) (MvPolynomial.map (algebraMap N R) p) = ε (Φ p) := by
      intro p
      rw [eval₂_map, hv]
      exact (eval₂_comp_left (ε.comp F.val.toRingHom) (algebraMap N F) z p).symm
    obtain ⟨y, hy, hy'⟩ := exists_zero_of_isRealClosed v (MvPolynomial.map (algebraMap N R) q)
      (MvPolynomial.map (algebraMap N R) (pderiv i q)) (x := fun i => ε (z i))
      (by rw [hval, (hker q).2 dvd_rfl, ZeroMemClass.coe_zero, map_zero])
      (by
        rw [hval]
        intro h0
        refine not_dvd_pderiv hi ((hker _).1 (Subtype.ext (ε.injective ?_)))
        rw [h0, ZeroMemClass.coe_zero, map_zero])
    refine ⟨y, ?_, i, ?_⟩
    · rwa [aeval_def, eval₂_eq_eval_map]
    · rwa [aeval_def, eval₂_eq_eval_map]
  obtain ⟨x, hx⟩ := hN _ q hprime hreal
  -- The point gives the homomorphism.
  let Ψ : MvPolynomial (Fin (s.card + 1)) N →ₐ[N] L := F.val.comp Φ
  have hle : Algebra.adjoin N (S : Set L) ≤ Ψ.range := by
    refine Algebra.adjoin_le fun y hy => ?_
    have h₁ := hSw ⟨y, hSF y hy⟩ (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    rw [← hΦ] at h₁
    obtain ⟨p, hp⟩ := h₁
    exact ⟨p, congrArg Subtype.val hp⟩
  refine ⟨(AlgHom.liftOfSurjective Ψ.rangeRestrict Ψ.rangeRestrict_surjective (aeval x) ?_).comp
    (Subalgebra.inclusion hle)⟩
  intro p hp
  have h₀ : Ψ.rangeRestrict p = 0 := RingHom.mem_ker.1 hp
  have h₁ : Φ p = 0 := Subtype.ext (show Ψ p = 0 from congrArg Subtype.val h₀)
  obtain ⟨c, rfl⟩ := (hker p).1 h₁
  change aeval x (q * c) = 0
  rw [map_mul, show aeval x q = 0 from hx, zero_mul]

/-- **Points in regular extensions, perfect fields.** Let `N` be a perfect field that has points on
hypersurfaces. Let `L` be an extension of `N` in which `N` is algebraically closed, and suppose that
all orders of `N` extend to `L`. Then every finitely generated subalgebra of `L` has a homomorphism
to `N`. -/
theorem HasHypersurfacePoints.exists_algHom {N L : Type u} [Field N] [PerfectField N] [Field L]
    [Algebra N L] (hN : HasHypersurfacePoints N) (hL : IsIntegrallyClosedIn N L)
    (hord : ∀ (R : Type u) [Field R] [Algebra N R], IsRealClosed R → Algebra.IsAlgebraic N R →
      ∃ (V : Type u) (_ : Field V) (_ : IsRealClosed V) (ε : L →+* V),
        ∀ x : N, IsSquare (algebraMap N R x) → IsSquare (ε (algebraMap N L x)))
    (S : Finset L) : Nonempty (Algebra.adjoin N (S : Set L) →ₐ[N] N) :=
  hN.exists_algHom_of_isDomain (TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hL _)
    hord S

end P0048
