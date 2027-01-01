module

public import Formalized.P0048.UnboundedAut
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Galois.Infinite

/-!
# P0048: a regular extension in which one polynomial gives prescribed extensions

Let `K` be a field of characteristic zero with the algebraic closure `Ω`, and let `q i` be finitely
many separable monic polynomials of degree `n` over `K`, with the roots `α i 0, …, α i (n - 1)` in
`Ω`. Let `P` be a generic monic polynomial of degree `n` over an algebraically closed field `Λ` as
in `Formalized.P0048.UnboundedAut`, and let `x i 0, …, x i (n - 1)` be the roots of `P - c i`, for
different constants `c i` from `K`. This file constructs a subfield `F` of `Λ` with two properties.

* It contains `K`, and every element of `F` that is algebraic over `K` belongs to `K`
  (`P0048.isIntegrallyClosedIn_twist`). In characteristic zero this means that `F` is a regular
  extension of `K`.
* `P` is a polynomial over `F`, and for every `i` the algebras `F[X]/(P - c i)` and `F[X]/(q i)` are
  isomorphic over `F` (`P0048.exists_relations`).

The field `F` is the fixed field of all automorphisms of `Λ` over `K` that fix the coefficients of
`P` and permute the roots `x i j` in the same way as the roots `α i j` (`P0048.twistSet`). Every
automorphism of `Ω` over `K` extends to an automorphism of this kind, because all permutations of
the rows are possible (`P0048.exists_mem_twistSet`). This gives the first property. The Lagrange
polynomials that map `α i j` to `x i j`, and `x i j` to `α i j`, have coefficients in `F`. This
gives the second property.

If finitely generated subalgebras of `F` have homomorphisms to `K`, then there is also a polynomial
over `K` with the second property (`P0048.exists_relations_of_algHom`).
-/

@[expose] public section

open Polynomial

namespace P0048

variable {K Ω Λ : Type*} [Field K] [Field Ω] [Field Λ] [Algebra K Ω] [Algebra Ω Λ] [Algebra K Λ]
  [IsScalarTower K Ω Λ] {n : ℕ} {ι : Type*}

/-! ### The field -/

/-- The automorphisms of `Λ` over `K` that fix the coefficients of `P` and permute the elements
`x i 0, …, x i (n - 1)` in the same way as the elements `α i 0, …, α i (n - 1)` of `Ω`. -/
def twistSet (K : Type*) [Field K] [Algebra K Λ] (P : Λ[X]) (x : ι → Fin n → Λ)
    (α : ι → Fin n → Ω) : Set (Λ ≃ₐ[K] Λ) :=
  {γ | P.map (γ : Λ →+* Λ) = P ∧ ∀ i j j',
    γ (algebraMap Ω Λ (α i j)) = algebraMap Ω Λ (α i j') → γ (x i j) = x i j'}

/-- The fixed field of a set of automorphisms. -/
def fixedBy (S : Set (Λ ≃ₐ[K] Λ)) : IntermediateField K Λ where
  carrier := {y | ∀ γ ∈ S, γ y = y}
  mul_mem' h h' γ hγ := by rw [map_mul, h γ hγ, h' γ hγ]
  add_mem' h h' γ hγ := by rw [map_add, h γ hγ, h' γ hγ]
  algebraMap_mem' a γ _ := γ.commutes a
  inv_mem' y h γ hγ := by rw [map_inv₀, h γ hγ]

theorem mem_fixedBy {S : Set (Λ ≃ₐ[K] Λ)} {y : Λ} : y ∈ fixedBy S ↔ ∀ γ ∈ S, γ y = y := Iff.rfl

/-- A polynomial whose coefficients are fixed by `S` is a polynomial over the fixed field. -/
theorem exists_map_eq_of_fixedBy {S : Set (Λ ≃ₐ[K] Λ)} {p : Λ[X]}
    (h : ∀ γ ∈ S, p.map (γ : Λ →+* Λ) = p) :
    ∃ q : (fixedBy S)[X], q.map (algebraMap (fixedBy S) Λ) = p := by
  refine (mem_lifts p).1 ((lifts_iff_coeff_lifts p).2 fun k => ?_)
  refine ⟨⟨p.coeff k, fun γ hγ => ?_⟩, rfl⟩
  conv_rhs => rw [← h γ hγ]
  rw [coeff_map]
  rfl

section Lift

variable [IsAlgClosed Ω] [IsAlgClosed Λ] [Finite ι] [Nonempty ι] {P : Λ[X]} {c : ι → K}
  {x : ι → Fin n → Λ} {α : ι → Fin n → Ω} {q : ι → K[X]}

/-- Every automorphism `g` of `Ω` over `K` extends to an automorphism of `Λ` in `twistSet`. -/
theorem exists_mem_twistSet (hn : (n : Ω) ≠ 0) (hx : IsRows P (fun i => algebraMap K Ω (c i)) x)
    (hmonic : P.Monic) (hdeg : P.natDegree = n)
    (hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k) (hc : Function.Injective c)
    (hα : ∀ i, Function.Injective (α i))
    (hq : ∀ i, (q i).map (algebraMap K Ω) = ∏ j, (X - C (α i j))) (g : Ω ≃ₐ[K] Ω) :
    ∃ γ ∈ twistSet K P x α, ∀ a, γ (algebraMap Ω Λ a) = algebraMap Ω Λ (g a) := by
  have hc' : Function.Injective fun i => algebraMap K Ω (c i) := (algebraMap K Ω).injective.comp hc
  -- extend `g` such that the coefficients of `P` are fixed
  obtain ⟨θ, hθΩ, hθ⟩ := exists_ringEquiv_extend hP hP (g : Ω ≃+* Ω)
  have hθP : P.map (θ : Λ →+* Λ) = P := by
    ext k
    rw [coeff_map]
    rcases lt_trichotomy k n with h | rfl | h
    · exact hθ ⟨k, h⟩
    · rw [← hdeg, hmonic.coeff_natDegree, map_one]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ h), map_zero]
  have hθc (i : ι) : θ (algebraMap Ω Λ (algebraMap K Ω (c i))) =
      algebraMap Ω Λ (algebraMap K Ω (c i)) := by
    rw [hθΩ]
    exact congrArg _ (g.commutes _)
  -- it permutes the rows, and `g` permutes the families `α i`
  choose σ hσ using fun i => exists_perm_of_map_eq (hx i)
    ((hx.isTranscendenceBasis hP i).1.injective) (map_sub_eq (hθc i) hθP)
  have hgq (i : ι) : ((q i).map (algebraMap K Ω)).map ((g : Ω ≃+* Ω) : Ω →+* Ω) =
      (q i).map (algebraMap K Ω) := by
    rw [Polynomial.map_map]
    exact congrArg ((q i).map ·) (RingHom.ext g.commutes)
  choose ρ hρ using fun i => exists_perm_of_map_eq (hq i) (hα i) (hgq i)
  obtain ⟨δ, hδ⟩ := hx.exists_permute hn hP hc' fun i => (σ i).symm.trans (ρ i)
  let γ : Λ ≃+* Λ := θ.trans δ
  have hγΩ (a : Ω) : γ (algebraMap Ω Λ a) = algebraMap Ω Λ (g a) :=
    (congrArg δ (hθΩ a)).trans (δ.commutes _)
  have hγx (i : ι) (j : Fin n) : γ (x i j) = x i (ρ i j) := by
    refine (congrArg δ (hσ i j)).trans ((hδ _ _).trans ?_)
    simp
  have hγK (a : K) : γ (algebraMap K Λ a) = algebraMap K Λ a := by
    rw [IsScalarTower.algebraMap_apply K Ω Λ, hγΩ, g.commutes]
  refine ⟨.ofCommutes γ hγK, ⟨?_, fun i j j' h => ?_⟩, hγΩ⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine hx.map_eq γ (l := i) ?_ (ρ i) (hγx i)
    rw [hγΩ, g.commutes]
  · have h₁ : algebraMap Ω Λ (α i (ρ i j)) = algebraMap Ω Λ (α i j') :=
      (congrArg _ (hρ i j)).symm.trans ((hγΩ _).symm.trans h)
    have h₂ := hα i ((algebraMap Ω Λ).injective h₁)
    exact (hγx i j).trans (congrArg (x i) h₂)

/-- The field `K` is relatively algebraically closed in the fixed field. -/
theorem isIntegrallyClosedIn_twist [IsGalois K Ω] (hn : (n : Ω) ≠ 0)
    (hx : IsRows P (fun i => algebraMap K Ω (c i)) x) (hmonic : P.Monic) (hdeg : P.natDegree = n)
    (hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k) (hc : Function.Injective c)
    (hα : ∀ i, Function.Injective (α i))
    (hq : ∀ i, (q i).map (algebraMap K Ω) = ∏ j, (X - C (α i j))) :
    IsIntegrallyClosedIn K (fixedBy (twistSet K P x α)) := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K _).injective, fun {y} hy => ?_⟩
  have hyK : IsIntegral K (y : Λ) := hy.map (fixedBy (twistSet K P x α)).val
  have hyΩ : IsIntegral Ω (y : Λ) := hyK.tower_top
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one Ω (y : Λ)
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hyΩ))
  have hfix (g : Ω ≃ₐ[K] Ω) : g a = a := by
    obtain ⟨γ, hγ, hγΩ⟩ := exists_mem_twistSet hn hx hmonic hdeg hP hc hα hq g
    refine (algebraMap Ω Λ).injective ?_
    rw [← hγΩ, ha]
    exact y.2 γ hγ
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2 hfix
  refine ⟨b, Subtype.ext ?_⟩
  rw [← ha, ← hb, ← IsScalarTower.algebraMap_apply]
  rfl

end Lift

/-! ### Interpolation -/

section Interpolation

/-- If an automorphism permutes the nodes and the values in the same way, then it fixes the
coefficients of the interpolation polynomial. -/
theorem map_interpolate_eq {F : Type*} [Field F] {v r : Fin n → F} (hv : Function.Injective v)
    {γ : F ≃+* F} (π : Equiv.Perm (Fin n)) (h : ∀ j, γ (v j) = v (π j))
    (h' : ∀ j, γ (r j) = r (π j)) :
    (Lagrange.interpolate Finset.univ v r).map (γ : F →+* F) =
      Lagrange.interpolate Finset.univ v r := by
  refine Lagrange.eq_interpolate_of_eval_eq r hv.injOn ?_ fun j _ => ?_
  · rw [degree_map_eq_of_injective (γ : F →+* F).injective]
    exact Lagrange.degree_interpolate_lt r hv.injOn
  · obtain ⟨i, rfl⟩ := π.surjective j
    rw [← h, eval_map, ← RingHom.coe_coe γ, eval₂_at_apply,
      Lagrange.eval_interpolate_at_node r hv.injOn (Finset.mem_univ i)]
    exact h' i

/-- A polynomial that vanishes at the different elements `y j` is divisible by the product of the
`X - y j`. -/
theorem prod_dvd_of_eval_eq_zero {F : Type*} [Field F] {y : Fin n → F} (hy : Function.Injective y)
    {p : F[X]} (h : ∀ j, p.eval (y j) = 0) : ∏ j, (X - C (y j)) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij => isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 (hy.ne hij)).isUnit) fun j _ => dvd_iff_isRoot.2 (h j)

end Interpolation

section Relations

variable {P : Λ[X]} {c : ι → K} {x : ι → Fin n → Λ} {α : ι → Fin n → Ω} {q : ι → K[X]}

/-- **The relations.** Over the fixed field `F` there are a polynomial `p` of degree `n` and, for
every `i`, polynomials `u` and `v` of degree less than `n` such that `X ↦ u` and `X ↦ v` are inverse
isomorphisms between `F[X]/(p - c i)` and `F[X]/(q i)`. -/
theorem exists_relations (hx : IsRows P (fun i => algebraMap K Ω (c i)) x)
    (hxi : ∀ i, Function.Injective (x i)) (hα : ∀ i, Function.Injective (α i))
    (hq : ∀ i, (q i).map (algebraMap K Ω) = ∏ j, (X - C (α i j))) :
    ∃ (p : (fixedBy (twistSet K P x α))[X]) (u v : ι → (fixedBy (twistSet K P x α))[X]),
      p.map (algebraMap _ Λ) = P ∧ ∀ i, (u i).degree < n ∧ (v i).degree < n ∧
        (q i).map (algebraMap K _) ∣ (p - C (algebraMap K _ (c i))).comp (u i) ∧
        (q i).map (algebraMap K _) ∣ (v i).comp (u i) - X := by
  let F := fixedBy (twistSet K P x α)
  let β (i : ι) (j : Fin n) : Λ := algebraMap Ω Λ (α i j)
  have hβ (i : ι) : Function.Injective (β i) := (algebraMap Ω Λ).injective.comp (hα i)
  have hqΛ (i : ι) : (q i).map (algebraMap K Λ) = ∏ j, (X - C (β i j)) := by
    rw [IsScalarTower.algebraMap_eq K Ω Λ, ← Polynomial.map_map, hq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [β]
  -- the automorphisms permute the nodes and the values in the same way
  have hperm (γ) (hγ : γ ∈ twistSet K P x α) (i : ι) : ∃ π : Equiv.Perm (Fin n),
      (∀ j, γ.toRingEquiv (β i j) = β i (π j)) ∧ ∀ j, γ.toRingEquiv (x i j) = x i (π j) := by
    obtain ⟨π, hπ⟩ := exists_perm_of_map_eq (hqΛ i) (hβ i) (γ := γ.toRingEquiv) (by
      rw [Polynomial.map_map]
      exact congrArg ((q i).map ·) (RingHom.ext γ.commutes))
    exact ⟨π, hπ, fun j => hγ.2 i j (π j) (hπ j)⟩
  obtain ⟨p, hp⟩ := exists_map_eq_of_fixedBy (S := twistSet K P x α) (p := P) fun γ hγ => hγ.1
  choose u hu using fun i => exists_map_eq_of_fixedBy (S := twistSet K P x α)
    (p := Lagrange.interpolate Finset.univ (β i) (x i)) fun γ hγ => by
      obtain ⟨π, h₁, h₂⟩ := hperm γ hγ i
      exact map_interpolate_eq (hβ i) π h₁ h₂
  choose v hv using fun i => exists_map_eq_of_fixedBy (S := twistSet K P x α)
    (p := Lagrange.interpolate Finset.univ (x i) (β i)) fun γ hγ => by
      obtain ⟨π, h₁, h₂⟩ := hperm γ hγ i
      exact map_interpolate_eq (hxi i) π h₂ h₁
  have hue (i : ι) (j : Fin n) : ((u i).map (algebraMap F Λ)).eval (β i j) = x i j := by
    rw [hu]
    exact Lagrange.eval_interpolate_at_node _ (hβ i).injOn (Finset.mem_univ j)
  have hve (i : ι) (j : Fin n) : ((v i).map (algebraMap F Λ)).eval (x i j) = β i j := by
    rw [hv]
    exact Lagrange.eval_interpolate_at_node _ (hxi i).injOn (Finset.mem_univ j)
  have hdvd (i : ι) (f : F[X]) (hf : ∀ j, (f.map (algebraMap F Λ)).eval (β i j) = 0) :
      (q i).map (algebraMap K F) ∣ f := by
    refine (Polynomial.map_dvd_map' (algebraMap F Λ)).1 ?_
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hqΛ]
    exact prod_dvd_of_eval_eq_zero (hβ i) hf
  refine ⟨p, u, v, hp, fun i => ⟨?_, ?_, hdvd i _ fun j => ?_, hdvd i _ fun j => ?_⟩⟩
  · rw [← degree_map (u i) (algebraMap F Λ), hu]
    simpa using Lagrange.degree_interpolate_lt (x i) (hβ i).injOn (s := Finset.univ)
  · rw [← degree_map (v i) (algebraMap F Λ), hv]
    simpa using Lagrange.degree_interpolate_lt (β i) (hxi i).injOn (s := Finset.univ)
  · rw [Polynomial.map_comp, eval_comp, hue, Polynomial.map_sub, hp, map_C,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K Ω Λ, hx i, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · rw [Polynomial.map_sub, Polynomial.map_comp, eval_sub, eval_comp, hue, hve, map_X, eval_X,
      sub_self]

end Relations

/-! ### Specialization -/

section Specialize

variable {F : Type*} [Field F] [Algebra K F] [Finite ι] {c : ι → K} {q : ι → K[X]}

/-- **Specialization.** Suppose that every finitely generated subalgebra of `F` over `K` has a
homomorphism to `K`. If polynomials `p`, `u i`, `v i` as in `P0048.exists_relations` exist over `F`,
then they exist over `K`. -/
theorem exists_relations_of_algHom
    (hF : ∀ S : Finset F, Nonempty (Algebra.adjoin K (S : Set F) →ₐ[K] K))
    (hq : ∀ i, (q i).Monic) {p : F[X]} {u v : ι → F[X]} (hmonic : p.Monic) (hdeg : p.natDegree = n)
    (h : ∀ i, (u i).degree < n ∧ (v i).degree < n ∧
      (q i).map (algebraMap K F) ∣ (p - C (algebraMap K F (c i))).comp (u i) ∧
      (q i).map (algebraMap K F) ∣ (v i).comp (u i) - X) :
    ∃ (p' : K[X]) (u' v' : ι → K[X]), p'.Monic ∧ p'.natDegree = n ∧
      ∀ i, (u' i).degree < n ∧ (v' i).degree < n ∧
        q i ∣ (p' - C (c i)).comp (u' i) ∧ q i ∣ (v' i).comp (u' i) - X := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset F := p.coeffs ∪ Finset.univ.biUnion fun i => (u i).coeffs ∪ (v i).coeffs
  obtain ⟨χ⟩ := hF S
  let A := Algebra.adjoin K (S : Set F)
  have hinj : Function.Injective (algebraMap A F) := Subtype.val_injective
  have hlift (f : F[X]) (hf : f.coeffs ⊆ S) : ∃ g : A[X], g.map (algebraMap A F) = f := by
    refine (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun k => ?_)
    by_cases hk : f.coeff k = 0
    · exact ⟨0, by rw [hk, map_zero]⟩
    · exact ⟨⟨f.coeff k, Algebra.subset_adjoin (hf (coeff_mem_coeffs hk))⟩, rfl⟩
  obtain ⟨p₁, hp₁⟩ := hlift p Finset.subset_union_left
  choose u₁ hu₁ using fun i => hlift (u i) fun _ hz => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hz⟩)
  choose v₁ hv₁ using fun i => hlift (v i) fun _ hz => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hz⟩)
  have hmonic₁ : p₁.Monic := (hinj.monic_map_iff).2 (hp₁ ▸ hmonic)
  have hqA (i : ι) : (q i).map (algebraMap K F) =
      ((q i).map (algebraMap K A)).map (algebraMap A F) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hqχ (i : ι) : ((q i).map (algebraMap K A)).map (χ : A →+* K) = q i := by
    rw [Polynomial.map_map]
    exact (congrArg ((q i).map ·) (RingHom.ext χ.commutes)).trans Polynomial.map_id
  have hdvd (i : ι) {f : A[X]} (hf : (q i).map (algebraMap K F) ∣ f.map (algebraMap A F)) :
      q i ∣ f.map (χ : A →+* K) := by
    rw [hqA, map_dvd_map _ hinj ((hq i).map _)] at hf
    exact hqχ i ▸ Polynomial.map_dvd (χ : A →+* K) hf
  refine ⟨p₁.map (χ : A →+* K), fun i => (u₁ i).map (χ : A →+* K),
    fun i => (v₁ i).map (χ : A →+* K), hmonic₁.map _, ?_, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hmonic₁.natDegree_map, ← hmonic₁.natDegree_map (algebraMap A F), hp₁, hdeg]
  · refine degree_map_le.trans_lt ?_
    rw [← degree_map_eq_of_injective hinj, hu₁]
    exact (h i).1
  · refine degree_map_le.trans_lt ?_
    rw [← degree_map_eq_of_injective hinj, hv₁]
    exact (h i).2.1
  · have := hdvd i (f := (p₁ - C (algebraMap K A (c i))).comp (u₁ i)) (by
      rw [Polynomial.map_comp, Polynomial.map_sub, hp₁, hu₁, map_C,
        ← IsScalarTower.algebraMap_apply]
      exact (h i).2.2.1)
    rw [Polynomial.map_comp, Polynomial.map_sub, map_C] at this
    convert this using 4
    exact (χ.commutes _).symm
  · have := hdvd i (f := (v₁ i).comp (u₁ i) - X) (by
      rw [Polynomial.map_sub, Polynomial.map_comp, hv₁, hu₁, map_X]
      exact (h i).2.2.2)
    rwa [Polynomial.map_sub, Polynomial.map_comp, map_X] at this

end Specialize

end P0048
