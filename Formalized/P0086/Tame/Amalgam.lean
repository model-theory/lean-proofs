module

public import Formalized.P0086.Tame.AlgebraicallyClosed
public import Formalized.P0086.Tame.FixedByHoms
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.GermSubfield
import Formalized.P0086.Tame.ImmediateCopies
import Formalized.P0086.Tame.RelativeClosure
import Formalized.P0086.Tame.Shift
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# P0086: free amalgams and twisted embeddings

Let `E` be a valued field with a nontrivial valuation, let `F` be a perfect henselian extension of
`E` in which `E` is relatively algebraically closed, and let `L` be a henselian extension of `E`. We
embed the algebraic closure `V` of `F` over the algebraic closure of `E` into an ultrapower of the
algebraic closure `Ω` of `L` (`P0086.Tame.exists_ringHom_germ_of_isAlgClosed`).

Suppose that `L` is algebraic over `E(Y)` for a family `Y` whose residues are algebraically
independent over the residue field of `E`. We show that every automorphism of `Ω` over `L` is
induced by an embedding that is trivial on `F` (`P0086.Tame.exists_twist`).
-/

@[expose] public section

open Filter IntermediateField IsLocalRing ValuationSubring

universe u

namespace P0086.Tame

/-- Perfect fields of characteristic `p` have `p`-divisible value groups and perfect residue
fields. -/
theorem isPerfectDivisible_of_perfectField {K : Type*} [Field K] [PerfectField K] (p : ℕ)
    [hp : Fact p.Prime] [CharP K p] (V : ValuationSubring K) : V.IsPerfectDivisible := by
  intro q hq hchar
  have h1 : ((p : ℕ) : ResidueField V) = 0 := by
    have h2 : ((p : ℕ) : V) = 0 := Subtype.ext (by
      rw [V.toSubring.coe_natCast]
      exact CharP.cast_eq_zero K p)
    rw [← map_natCast (residue V), h2, map_zero]
  obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.out).1
    ((CharP.cast_eq_zero_iff (ResidueField V) q p).1 h1)
  have hsurj (x : K) : ∃ y, y ^ q = x := surjective_frobenius K q x
  refine ⟨fun γ => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := V.valuation_surjective γ
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨V.valuation y, (map_pow _ _ _).symm⟩
  · have : Fact q.Prime := ⟨hq⟩
    have : PerfectRing (ResidueField V) q := PerfectRing.ofSurjective _ q fun x => by
      obtain ⟨x, rfl⟩ := residue_surjective x
      obtain ⟨y, hy⟩ := hsurj x
      have hyV : y ∈ V := by
        rw [← V.valuation_le_one_iff]
        refine (pow_le_one_iff_of_nonneg zero_le hq.ne_zero).1 ?_
        rw [← map_pow, hy]
        exact (V.valuation_le_one_iff _).2 x.2
      exact ⟨residue V ⟨y, hyV⟩, (map_pow (residue V) _ _).symm.trans
        (congrArg _ (Subtype.ext hy))⟩
    exact PerfectRing.toPerfectField _ q

/-- **A free amalgam over an algebraically closed field.** Let `A₁` be an algebraically closed
subfield of the algebraically closed valued field `(V, O)` with a nontrivial valuation, and let `ι`
be an embedding of `A₁` into an algebraically closed valued field `(Ω, O')`. Then `V` has an
embedding over `A₁` into an ultrapower of `Ω` such that the endomorphisms of `Ω` that fix the image
of `A₁` act trivially on the image of `V`. -/
theorem exists_ringHom_germ_of_isAlgClosed {V Ω : Type u} [Field V] [IsAlgClosed V] [Field Ω]
    {O : ValuationSubring V} {O' : ValuationSubring Ω} {A₁ : Subfield V} [IsAlgClosed A₁]
    (hA : O.comap A₁.subtype ≠ ⊤) {ι : A₁ →+* Ω} (hι : O'.comap ι = O.comap A₁.subtype) :
    ∃ (I : Type u) (D : Ultrafilter I) (j : V →+* (D : Filter I).Germ Ω),
      (∀ c : A₁, j c = Germ.constRingHom Ω (D : Filter I) (ι c)) ∧ (O'.germ D).comap j = O ∧
        ∀ h : Ω →+* Ω, (∀ c, h (ι c) = ι c) → ∀ x, h.mapGerm (D : Filter I) (j x) = j x := by
  obtain ⟨I, D, j₀, hj₀, hO, -⟩ := (isElementarySubfield_of_isAlgClosed hA).exists_ringHom_germ
  refine ⟨I, D, (ι.mapGerm (D : Filter I)).comp j₀, fun c => ?_, ?_, fun h hh x => ?_⟩
  · rw [RingHom.comp_apply, hj₀]
    exact ι.mapGerm_coe _ fun _ => c
  · rw [← ValuationSubring.comap_comap, germ_comap_mapGerm, hι, hO]
  · rw [RingHom.comp_apply]
    refine (j₀ x).inductionOn fun f => ?_
    rw [RingHom.mapGerm_coe, RingHom.mapGerm_coe]
    exact congrArg _ (funext fun n => hh (f n))

/-- A homomorphism whose values lie in the image of an injective homomorphism factors. -/
theorem exists_ringHom_comp_eq {A B C : Type*} [Field A] [Field B] [Field C] (i : A →+* C)
    (f : B →+* C) (h : ∀ b, ∃ a, i a = f b) : ∃ g : B →+* A, ∀ b, i (g b) = f b := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_one' := i.injective (by rw [hg, map_one, map_one])
           map_zero' := i.injective (by rw [hg, map_zero, map_zero])
           map_mul' := fun x y => i.injective (by rw [hg, map_mul, map_mul, hg, hg])
           map_add' := fun x y => i.injective (by rw [hg, map_add, map_add, hg, hg]) }, hg⟩

/-- The value of a polynomial at elements with independent residues does not change if an isometric
homomorphism is applied to the coefficients. -/
theorem valuation_eval₂_map_eq {V Ω I : Type*} [Field V] [Field Ω] [Algebra V Ω]
    {O : ValuationSubring Ω} {y : I → Ω} (hy : ∀ k, y k ∈ O)
    (hind : ∀ Q : MvPolynomial I (ResidueField (O.comap (algebraMap V Ω))),
      Q.eval₂ (residueFieldMap rfl) (fun k => residue O ⟨y k, hy k⟩) = 0 → Q = 0) {g : V →+* V}
    (hg : ∀ v, O.valuation (algebraMap V Ω (g v)) = O.valuation (algebraMap V Ω v))
    (P : MvPolynomial I V) :
    O.valuation ((P.map g).eval₂ (algebraMap V Ω) y) =
      O.valuation (P.eval₂ (algebraMap V Ω) y) := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero]
  obtain ⟨ν, hν, hmax⟩ := P.support.exists_max_image
    (fun μ => O.valuation (algebraMap V Ω (P.coeff μ))) (MvPolynomial.support_nonempty.2 hP)
  have hν' : P.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.1 hν
  have hmax' (μ : I →₀ ℕ) : O.valuation (algebraMap V Ω (P.coeff μ)) ≤
      O.valuation (algebraMap V Ω (P.coeff ν)) := by
    by_cases hμ : μ ∈ P.support
    · exact hmax μ hμ
    · rw [MvPolynomial.notMem_support_iff.1 hμ, map_zero, map_zero]
      exact zero_le
  rw [(valuation_eval₂_eq hy hind hν' hmax' (k₁ := ⊤) (fun _ => trivial) fun _ => trivial).1,
    (valuation_eval₂_eq hy hind (P := P.map g) (ν := ν) (k₁ := ⊤) ?_ ?_ (fun _ => trivial)
      fun _ => trivial).1, MvPolynomial.coeff_map, hg]
  · rw [MvPolynomial.coeff_map]
    exact (_root_.map_ne_zero g).2 hν'
  · intro μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hg, hg]
    exact hmax' μ

/-! ### Twisted embeddings -/

section Twist

variable {E F L V Ω : Type u} [Field E] [Field F] [Field L] [Field V] [Field Ω] [Algebra E F]
  [Algebra F V] [Algebra E V] [IsScalarTower E F V] [Algebra E L] [Algebra L Ω] [Algebra E Ω]
  [IsScalarTower E L Ω] [IsAlgClosed V] [Algebra.IsAlgebraic F V] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic L Ω] [PerfectField E] [PerfectField F] {O : ValuationSubring V}
  {O' : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap F V))]
  [HenselianLocalRing (O'.comap (algebraMap L Ω))]

/-- **Twisted embeddings.** In the situation of the free amalgam let `Ω₁` be an algebraically closed
field between the images of `V` and `Ω` and the ultrapower `G` of `Ω` that is algebraic over the
field generated by `V` and a family `Y` in `L`. Here the residues of `Y` are algebraically
independent over the residue field of `V`, and `L` is algebraic over `E(Y)`. For every automorphism
`σ` of `Ω` over `L` there is an isometric embedding of `Ω₁` into `G` that is the given embedding on
the image of `F` and that acts on the image of `Ω` like `σ`. -/
theorem exists_twist (hrel : ∀ y : F, IsAlgebraic E y → ∃ c : E, algebraMap E F c = y)
    {I : Type u} {D : Ultrafilter I} {ι : algebraicClosure E V →ₐ[E] Ω}
    {j : V →+* (D : Filter I).Germ Ω}
    (hj : ∀ c : algebraicClosure E V, j c = Germ.constRingHom Ω (D : Filter I) (ι c))
    (hjO : (O'.germ D).comap j = O)
    (hjh : ∀ h : Ω →+* Ω, (∀ c, h (ι c) = ι c) → ∀ x, h.mapGerm (D : Filter I) (j x) = j x)
    {K : Type*} {Y : K → L} (hL : ∀ y : L, IsAlgebraic (adjoin E (Set.range Y)) y)
    (hyO : ∀ k, Germ.constRingHom Ω (D : Filter I) (algebraMap L Ω (Y k)) ∈ O'.germ D)
    (hind : letI := j.toAlgebra
      ∀ Q : MvPolynomial K (ResidueField ((O'.germ D).comap (algebraMap V _))),
        Q.eval₂ (residueFieldMap rfl) (fun k => residue (O'.germ D) ⟨_, hyO k⟩) = 0 → Q = 0)
    {Ω₁ : Type u} [Field Ω₁] [IsAlgClosed Ω₁] {i₁ : Ω₁ →+* (D : Filter I).Germ Ω} {jV : V →+* Ω₁}
    (hjV : ∀ x, i₁ (jV x) = j x) {c₁ : Ω →+* Ω₁}
    (hc₁ : ∀ b, i₁ (c₁ b) = Germ.constRingHom Ω (D : Filter I) b)
    (hΩ₁ : ∀ z : Ω₁, IsAlgebraic (Subfield.closure
      (Set.range jV ∪ Set.range fun k => c₁ (algebraMap L Ω (Y k)))) z) (σ : Ω ≃ₐ[L] Ω) :
    ∃ ψ : Ω₁ →+* (D : Filter I).Germ Ω, (O'.germ D).comap ψ = (O'.germ D).comap i₁ ∧
      (∀ x : F, ψ (jV (algebraMap F V x)) = i₁ (jV (algebraMap F V x))) ∧
        ∀ b : Ω, ψ (c₁ b) = i₁ (c₁ (σ b)) := by
  classical
  let κ := Germ.constRingHom Ω (D : Filter I)
  let A := algebraicClosure E V
  have hκ : Function.Injective κ := κ.injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  -- the automorphism of the algebraic closure of `E`
  have hιalg (b : Ω) (hb : IsAlgebraic E b) : ∃ a : A, ι a = b := by
    let _ : Algebra A Ω := (ι : A →+* Ω).toAlgebra
    have : IsScalarTower E A Ω := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
    exact mem_range_of_isAlgebraic (hb.tower_top A)
  obtain ⟨σA, hσA⟩ := exists_ringHom_comp_eq (ι : A →+* Ω) ((σ : Ω →+* Ω).comp (ι : A →+* Ω))
    fun a => hιalg _ ((Algebra.IsAlgebraic.isAlgebraic (R := E) a).algHom
      (((σ : Ω →ₐ[L] Ω).restrictScalars E).comp ι))
  have hσE (e : E) : σ (algebraMap E Ω e) = algebraMap E Ω e := by
    rw [IsScalarTower.algebraMap_apply E L Ω, σ.commutes]
  obtain ⟨gF, hgF⟩ := exists_algEquiv_forall_mem_eq (C := E) (U := F) (Ω := V) hrel
    { σA with
      commutes' := fun e => (ι : A →+* Ω).injective ((hσA _).trans (by
        change σ (ι (algebraMap E A e)) = ι (algebraMap E A e)
        rw [ι.commutes, hσE])) }
  have hgFA (a : A) : j (gF a) = κ (σ (ι a)) := by
    rw [hgF a]
    exact (hj _).trans (congrArg κ (hσA a))
  -- the twisted embedding of the field that is generated by `V` and `Y`
  let y₁ (k : K) : Ω₁ := c₁ (algebraMap L Ω (Y k))
  let f₁ : MvPolynomial K V →+* Ω₁ := MvPolynomial.eval₂Hom jV y₁
  let f₂ : MvPolynomial K V →+* (D : Filter I).Germ Ω :=
    (MvPolynomial.eval₂Hom j fun k => κ (algebraMap L Ω (Y k))).comp
      (MvPolynomial.map (gF : V →+* V))
  have hf₁ (r : MvPolynomial K V) :
      i₁ (f₁ r) = r.eval₂ j fun k => κ (algebraMap L Ω (Y k)) := by
    refine (MvPolynomial.eval₂_comp_left i₁ jV y₁ r).trans ?_
    rw [show i₁.comp jV = j from RingHom.ext hjV,
      show i₁ ∘ y₁ = fun k => κ (algebraMap L Ω (Y k)) from funext fun k => hc₁ _]
  let _ : Algebra V ((D : Filter I).Germ Ω) := j.toAlgebra
  have hgFval (v : V) : (O'.germ D).valuation (j (gF v)) = (O'.germ D).valuation (j v) := by
    rw [← (O'.germ D).valuation_comap_eq_iff j, hjO]
    exact valuation_algEquiv_apply gF v
  have hval (r : MvPolynomial K V) :
      (O'.germ D).valuation (f₂ r) = (O'.germ D).valuation (i₁ (f₁ r)) := by
    rw [hf₁]
    exact valuation_eval₂_map_eq hyO hind hgFval r
  let K₀ : Subfield Ω₁ := Subfield.closure (Set.range jV ∪ Set.range y₁)
  have : Algebra.IsAlgebraic K₀ Ω₁ := ⟨hΩ₁⟩
  have hK₀ : Subring.closure (Set.range jV ∪ Set.range y₁) ≤ f₁.range := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨v, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨MvPolynomial.C v, MvPolynomial.eval₂_C _ _ _⟩
    · exact ⟨MvPolynomial.X k, MvPolynomial.eval₂_X _ _ _⟩
  obtain ⟨ψ₁, hψ₁, hψ₁O⟩ := ((O'.germ D).comap i₁).exists_ringHom_comap_eq (O'.germ D) f₁ f₂
    (fun r s => by rw [(O'.germ D).valuation_comap_le_iff, hval, hval]) K₀ fun x hx => by
      obtain ⟨r, hr, s, hs, rfl⟩ := Subfield.mem_closure_iff.1 hx
      obtain ⟨r', rfl⟩ := hK₀ hr
      obtain ⟨s', rfl⟩ := hK₀ hs
      exact ⟨r', s', rfl⟩
  have hψ₁V (v : V) : ψ₁ (jV v) = j (gF v) := by
    have h1 := hψ₁ (MvPolynomial.C v)
    rw [show f₁ (MvPolynomial.C v) = jV v from MvPolynomial.eval₂_C _ _ _] at h1
    refine h1.trans ?_
    rw [RingHom.comp_apply, MvPolynomial.map_C]
    exact MvPolynomial.eval₂_C _ _ _
  have hψ₁Y (k : K) : ψ₁ (y₁ k) = κ (algebraMap L Ω (Y k)) := by
    have h1 := hψ₁ (MvPolynomial.X k)
    rw [show f₁ (MvPolynomial.X k) = y₁ k from MvPolynomial.eval₂_X _ _ _] at h1
    refine h1.trans ?_
    rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact MvPolynomial.eval₂_X _ _ _
  have hψ₁A (a : A) : ψ₁ (c₁ (ι a)) = κ (σ (ι a)) := by
    have h1 : c₁ (ι a) = jV a := i₁.injective (by rw [hc₁, hjV, hj])
    rw [h1, hψ₁V, hgFA]
  -- on the constants it is given by an automorphism of `Ω`
  let M := adjoin E (Set.range Y)
  have hM (x : L) (hx : x ∈ M) : ψ₁ (c₁ (algebraMap L Ω x)) = κ (algebraMap L Ω x) := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hψ₁Y k
    | algebraMap e =>
      have h1 := hψ₁A (algebraMap E A e)
      rwa [ι.commutes, hσE, IsScalarTower.algebraMap_apply E L Ω] at h1
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | inv x _ hx => simp only [map_inv₀, hx]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  have : Algebra.IsAlgebraic M L := ⟨hL⟩
  have hMΩ (b : Ω) : IsAlgebraic M b :=
    (Algebra.IsAlgebraic.isAlgebraic (R := L) b).restrictScalars M
  obtain ⟨σ₁, hσ₁⟩ := exists_ringHom_comp_eq κ (ψ₁.comp c₁) fun b => by
    let _ : Algebra Ω ((D : Filter I).Germ Ω) := κ.toAlgebra
    exact mem_range_of_isAlgebraic ((hMΩ b).ringHom_of_comp_eq (algebraMap M Ω) (ψ₁.comp c₁)
      (algebraMap M Ω).injective (RingHom.ext fun x => (hM x x.2).symm))
  have hσ₁ι (a : A) : σ₁ (ι a) = σ (ι a) := hκ ((hσ₁ _).trans (hψ₁A a))
  have hσ₁M (x : L) (hx : x ∈ M) : σ₁ (algebraMap L Ω x) = algebraMap L Ω x :=
    hκ ((hσ₁ _).trans (hM x hx))
  have hσ₁surj : Function.Surjective σ₁ := by
    have : Algebra.IsAlgebraic (algebraMap M Ω).fieldRange Ω := ⟨fun b =>
      (hMΩ b).ringHom_of_comp_eq (algebraMap M Ω).rangeRestrictField (RingHom.id Ω)
        (RingHom.injective _) rfl⟩
    refine surjective_of_le_fieldRange σ₁ (K := (algebraMap M Ω).fieldRange) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hσ₁M x x.2⟩
  let τ : Ω ≃+* Ω := RingEquiv.ofBijective σ₁ ⟨σ₁.injective, hσ₁surj⟩
  let h : Ω →+* Ω := (σ : Ω →+* Ω).comp (τ.symm : Ω →+* Ω)
  have hh (b : Ω) : h (σ₁ b) = σ b := congrArg σ (τ.symm_apply_apply b)
  have hhι (a : A) : h (ι a) = ι a := by
    obtain ⟨a', ha'⟩ := hιalg (σ.symm (ι a)) ((Algebra.IsAlgebraic.isAlgebraic (R := E) a).algHom
      (((σ.symm : Ω →ₐ[L] Ω).restrictScalars E).comp ι))
    have h1 : σ (ι a') = ι a := by rw [ha', σ.apply_symm_apply]
    rw [← h1, ← hσ₁ι, hh, hσ₁ι]
  -- the automorphisms are isometric
  have hσO : O'.comap (σ : Ω →+* Ω) = O' := by
    refine eq_of_comap_eq (O'.comap (algebraMap L Ω)) ?_ rfl
    rw [ValuationSubring.comap_comap]
    exact congrArg O'.comap (RingHom.ext fun x => σ.commutes x)
  have hκO : (O'.germ D).comap κ = O' := germ_comap_constRingHom O' D
  have hσ₁O : O'.comap σ₁ = O' := by
    have h1 : ((O'.germ D).comap κ).comap σ₁ = ((O'.germ D).comap ψ₁).comap c₁ := by
      rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap]
      exact congrArg (O'.germ D).comap (RingHom.ext hσ₁)
    have h2 : ((O'.germ D).comap i₁).comap c₁ = (O'.germ D).comap κ := by
      rw [ValuationSubring.comap_comap]
      exact congrArg (O'.germ D).comap (RingHom.ext hc₁)
    rw [hψ₁O, h2, hκO] at h1
    exact h1
  have hhO : O'.comap h = O' := by
    have h1 : O'.comap (τ.symm : Ω →+* Ω) = O' := by
      ext b
      have h2 : τ.symm b ∈ O'.comap σ₁ ↔ τ.symm b ∈ O' := by rw [hσ₁O]
      have h3 : σ₁ (τ.symm b) = b := τ.apply_symm_apply b
      rw [ValuationSubring.mem_comap, h3] at h2
      exact h2.symm
    have h2 : (O'.comap (σ : Ω →+* Ω)).comap (τ.symm : Ω →+* Ω) = O' := by rw [hσO, h1]
    exact h2
  refine ⟨(h.mapGerm (D : Filter I)).comp ψ₁, ?_, fun x => ?_, fun b => ?_⟩
  · rw [← ValuationSubring.comap_comap, germ_comap_mapGerm, hhO, hψ₁O]
  · rw [RingHom.comp_apply, hψ₁V, gF.commutes, hjh h hhι, hjV]
  · have h1 : ψ₁ (c₁ b) = κ (σ₁ b) := (hσ₁ b).symm
    rw [RingHom.comp_apply, h1, hc₁, ← hh]
    exact h.mapGerm_coe _ fun _ => σ₁ b

end Twist

end P0086.Tame
