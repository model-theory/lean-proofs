module

public import Formalized.P0102.AlgebraicClosure
public import Formalized.P0102.FunctionFieldUniqueness
public import Formalized.P0102.NumberFieldUniqueness
public import Formalized.P0102.StandardFields
public import Formalized.P0102.UltraproductField
public import Formalized.Common.GaugedLogic.ModelCompanion

/-!
# The fields of algebraic functions in models of `T*_e`

Let `k` be a field. The field `k(t)^alg[r]` is the algebraic closure of `k(t)` with the height for
which `t` has the height `r > 0` and the elements of `k` have the height `0`. By the theorem on
uniqueness an algebraically closed globally valued field that contains `k`, with trivial heights,
and an element of height `r` contains a copy of `k(t)^alg[r]`. We apply this to the bounded
ultraproducts of the fields `𝔽_p(t)^alg[1]`, which are models of the common theory `T*_e` of the
standard fields and contain elements of every height `r ≥ 0`. So the fields `𝔽_q(t)^alg[r]` and
`ℚ(t)^alg[r]` embed into models of `T*_e`; for the second one the prime numbers `p` tend to
infinity.

## Main results

* `P0102.GVFHeight.exists_ringHom_algFun`: the embeddings of the field `k(t)^alg` into an
  algebraically closed field with a global height.
* `P0102.GVFHeight.isExistentiallyClosed_of_smul`: existential closedness does not change if all
  heights are multiplied by a positive number.
* `P0102.exists_emb_heightAlgFun_zmod`, `P0102.exists_emb_heightAlgFun_rat`: the fields
  `𝔽_q(t)^alg[r]` and `ℚ(t)^alg[r]` embed into models of `T*_e`.
-/

@[expose] public section

open FirstOrder GaugedLogic TauCeti MvPolynomial Filter Topology
open scoped IntermediateField

universe u w w'

namespace P0102

variable {e : ℝ}

/-! ### The field of algebraic functions as a subfield -/

theorem transcendental_algebraMap_X (k : Type u) [Field k] :
    Transcendental k (algebraMap (RatFunc k) (AlgFun k) RatFunc.X) := by
  rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (AlgFun k)).injective]
  exact RatFunc.transcendental_X

theorem algebraMap_eq_algEquivOfTranscendental (k : Type u) [Field k] (u : RatFunc k) :
    algebraMap (RatFunc k) (AlgFun k) u =
      RatFunc.algEquivOfTranscendental _ (transcendental_algebraMap_X k) u := by
  rw [RatFunc.algEquivOfTranscendental_apply, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_algebraMap_apply, ← map_div₀]
  congr 1
  conv_lhs => rw [← RatFunc.num_div_denom u]
  simp

instance (k : Type u) [Field k] :
    Algebra.IsAlgebraic k⟮algebraMap (RatFunc k) (AlgFun k) RatFunc.X⟯ (AlgFun k) := by
  let φ := RatFunc.algEquivOfTranscendental _ (transcendental_algebraMap_X k)
  let _ : Algebra (RatFunc k) k⟮algebraMap (RatFunc k) (AlgFun k) RatFunc.X⟯ :=
    φ.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) k⟮algebraMap (RatFunc k) (AlgFun k) RatFunc.X⟯ (AlgFun k) :=
    .of_algebraMap_eq (algebraMap_eq_algEquivOfTranscendental k)
  exact .tower_top (K := RatFunc k) _

/-- The elements of `k` have the height `0` in `k(t)^alg`. -/
theorem heightAlgFun_ht_algebraMap {k : Type u} [Field k] (c : k) :
    (heightAlgFun k).ht (algebraMap k (AlgFun k) c) = 0 := by
  have h : ![algebraMap k (AlgFun k) c, 1] = algebraMap k (AlgFun k) ∘ ![c, 1] := by
    funext i
    fin_cases i <;> simp
  rw [GVFHeight.ht, h, heightAlgFun_algebraMap k (Function.ne_iff.2 ⟨1, by simp⟩)]

namespace GVFHeight

/-- Let `U` be an algebraically closed field with a global height for which all elements of a
subfield `k` have the height `0`. If `U` contains an element `z` of height `r > 0`, then the field
`k(t)^alg` with the height multiplied by `r` embeds into `U`. -/
theorem exists_ringHom_algFun {k : Type u} [Field k] {U : Type w} [Field U] [IsAlgClosed U]
    (H : GVFHeight e U) (a : k →+* U) (ha : ∀ c, H.ht (a c) = 0) {z : U} {r : ℝ} (hr : 0 < r)
    (hz : H.ht z = r) : ∃ f : AlgFun k →+* U, ∀ {n : ℕ} (x : Fin n → AlgFun k),
      H.toFun (f ∘ x) = ((heightAlgFun k).smul hr).toFun x := by
  let _ := a.toAlgebra
  have hz' : Transcendental k z := fun h => hr.ne' (hz ▸ H.ht_eq_zero_of_isAlgebraic ha h)
  let g : RatFunc k →ₐ[k] U :=
    (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental z hz').toAlgHom
  let _ : Algebra (RatFunc k) U := g.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) U := .of_algebraMap_eq fun c => (g.commutes c).symm
  let f : AlgFun k →ₐ[RatFunc k] U := IsAlgClosed.lift
  refine ⟨f, fun x => ?_⟩
  refine toFun_eq_of_ht (k := k) (algebraMap (RatFunc k) (AlgFun k) RatFunc.X)
    (H.comap f.toRingHom) ((heightAlgFun k).smul hr) (fun c => ?_) (fun c => ?_) ?_ x
  · rw [comap_ht]
    refine Eq.trans (congrArg _ ?_) (ha c)
    exact (f.restrictScalars k).commutes c
  · rw [smul_ht, heightAlgFun_ht_algebraMap, mul_zero]
  · rw [comap_ht, smul_ht, heightAlgFun_ht_X, mul_one, ← hz]
    refine congrArg _ ((f.commutes RatFunc.X).trans ?_)
    exact RatFunc.algEquivOfTranscendental_X z hz'

/-- Existential closedness does not change if the heights are multiplied by a positive number. -/
theorem isExistentiallyClosed_of_smul {K : Type w} {L : Type w'} [Field K] [Field L] {e₁ e₂ : ℝ}
    {H : GVFHeight e₁ K} {H' : GVFHeight e₁ L} {f : K →+* L}
    {hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x} {G : GVFHeight e₂ K}
    {G' : GVFHeight e₂ L} (hg : ∀ {n : ℕ} (x : Fin n → K), G'.toFun (f ∘ x) = G.toFun x) {r : ℝ}
    (hr : 0 < r) (h1 : ∀ {n : ℕ} (x : Fin n → K), x ≠ 0 → G.toFun x = r * H.toFun x)
    (h2 : ∀ {n : ℕ} (x : Fin n → L), x ≠ 0 → G'.toFun x = r * H'.toFun x)
    (h : (H.toEmb H' f hf).IsExistentiallyClosed) : (G.toEmb G' f hg).IsExistentiallyClosed := by
  refine (isExistentiallyClosed_toEmb_iff hg).2 fun m a P g 𝓕 ε hε hP hg h𝓕 => ?_
  -- the entries of the tuples are not `0`
  obtain ⟨a', h3, h4, h5⟩ := exists_eval_of_isExistentiallyClosed hf h a P
    (g * ∏ F ∈ 𝓕, ∏ i, F.2 i) 𝓕 (div_pos hε hr) hP (by
      rw [eval₂_mul, eval₂_prod]
      refine mul_ne_zero hg (Finset.prod_ne_zero_iff.2 fun F hF => ?_)
      rw [eval₂_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ => h𝓕 F hF i)
  rw [map_mul, map_prod] at h4
  refine ⟨a', h3, left_ne_zero_of_mul h4, fun F hF => ?_⟩
  have h6 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h4) F hF
  rw [map_prod] at h6
  rw [h1 _ (Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.1 h6 0 (Finset.mem_univ _)⟩),
    h2 _ (Function.ne_iff.2 ⟨0, h𝓕 F hF 0⟩), ← mul_sub, abs_mul, abs_of_pos hr]
  exact (lt_div_iff₀' hr).1 (h5 F hF)

end GVFHeight

/-! ### Ultraproducts of the fields `𝔽_p(t)^alg[1]` -/

section Ultraproduct

variable (he : 0 ≤ e) (p : ℕ → ℕ) [∀ i, Fact (p i).Prime]

/-- The heights of the fields `𝔽_p(t)^alg[1]` for a sequence of prime numbers `p`. -/
noncomputable abbrev heightSeq (i : ℕ) : GVFHeight e (AlgFun (ZMod (p i))) :=
  (heightStdF (p i)).ofLE he

theorem natCast_ultraproduct_eq_zero_iff (n : ℕ) :
    (n : Ultraproduct (fun i => (heightSeq he p i).toStr) (hyperfilter ℕ)) = 0 ↔
      ∀ᶠ i in hyperfilter ℕ, p i ∣ n := by
  have h := GVFHeight.aeval_mk_eq_zero_iff (H := heightSeq he p) (D := hyperfilter ℕ)
    (fun x : Empty => x.elim) (n : MvPolynomial Empty ℤ)
  simp only [map_natCast] at h
  refine h.trans (eventually_congr (.of_forall fun i => ?_))
  have : CharP (AlgFun (ZMod (p i))) (p i) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (p i)) (AlgFun (ZMod (p i)))).injective (p i)
  exact CharP.cast_eq_zero_iff (AlgFun (ZMod (p i))) (p i) n

/-- The bounded ultraproduct of the fields `𝔽_p(t)^alg[1]` for a sequence of prime numbers `p`
contains elements of every height `r ≥ 0`. -/
theorem exists_ht_eq {r : ℝ} (hr : 0 ≤ r) :
    ∃ z, (GVFHeight.ultraproduct (heightSeq he p) (hyperfilter ℕ)).ht z = r := by
  have h1 (i : ℕ) : ∃ y, (heightSeq he p i).ht y ∈ Set.Ioo r (r + 1 / (i + 1 : ℝ)) :=
    (heightSeq he p i).exists_ht_mem_Ioo ((heightAlgFun_ht_X (ZMod (p i))).symm ▸ one_pos) hr
      (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose y hy using h1
  let y' : BddSeq (fun i => (heightSeq he p i).toStr) (hyperfilter ℕ) :=
    ⟨y, r + 1, .of_forall fun i => (hy i).2.le.trans (add_le_add_right (by
      rw [div_le_one (Nat.cast_add_one_pos i)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg i)) _)⟩
  refine ⟨Ultraproduct.mk y', tendsto_nhds_unique (GVFHeight.tendsto_ht_mk y') ?_⟩
  refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun i => (hy i).1.le)
    fun i => (hy i).2.le

/-- Let `k` be a subfield of the bounded ultraproduct of the fields `𝔽_p(t)^alg[1]` for a sequence
of prime numbers `p` whose elements have the height `0`. Then the field `k(t)^alg` with any positive
multiple of the standard height embeds into a model of `T*_e`. -/
theorem exists_emb_of_ringHom_ultraproduct {k : Type} [Field k]
    (a : k →+* Ultraproduct (fun i => (heightSeq he p i).toStr) (hyperfilter ℕ))
    (ha : ∀ c, (GVFHeight.ultraproduct (heightSeq he p) (hyperfilter ℕ)).ht (a c) = 0) {r : ℝ}
    (hr : 0 < r) (h : r * 0 ≤ e) : ∃ N : Str.{0, 0, 0} (moduli e), Models N (Tstar e) ∧
      Nonempty (Emb gvf (((heightAlgFun k).smul hr).ofLE h).toStr N) := by
  have := GVFHeight.isAlgClosed_ultraproduct (H := heightSeq he p) (D := hyperfilter ℕ)
  obtain ⟨z, hz⟩ := exists_ht_eq he p hr.le
  obtain ⟨f, hf⟩ := GVFHeight.exists_ringHom_algFun _ a ha hr hz
  refine ⟨GaugedLogic.ultraproduct (fun i => (heightSeq he p i).toStr) (hyperfilter ℕ), ?_,
    ⟨GVFHeight.toStr_ultraproduct (heightSeq he p) _ ▸
      (((heightAlgFun k).smul hr).ofLE h).toEmb _ f hf⟩⟩
  rw [Tstar_eq_commonTheory he]
  exact models_ultraproduct fun i => models_commonTheory (.inl ⟨p i, inferInstance, he, rfl⟩)

end Ultraproduct

/-- For a prime number `q` and a real number `r > 0` the field `𝔽_q(t)^alg[r]` embeds into a model
of `T*_e`. -/
theorem exists_emb_heightAlgFun_zmod (he : 0 ≤ e) (q : ℕ) [Fact q.Prime] {r : ℝ} (hr : 0 < r)
    (h : r * 0 ≤ e) : ∃ N : Str.{0, 0, 0} (moduli e), Models N (Tstar e) ∧
      Nonempty (Emb gvf (((heightAlgFun (ZMod q)).smul hr).ofLE h).toStr N) := by
  have h1 := (natCast_ultraproduct_eq_zero_iff he (fun _ => q) q).2 (.of_forall fun _ => dvd_rfl)
  have : CharP (Ultraproduct (fun i => (heightSeq he (fun _ => q) i).toStr) (hyperfilter ℕ)) q :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 h1
  exact exists_emb_of_ringHom_ultraproduct he (fun _ => q) (ZMod.castHom dvd_rfl _)
    (GVFHeight.ht_map_zmod_eq_zero _ q _) hr h

/-- For a real number `r > 0` the field `ℚ(t)^alg[r]` embeds into a model of `T*_e`. -/
theorem exists_emb_heightAlgFun_rat (he : 0 ≤ e) {r : ℝ} (hr : 0 < r) (h : r * 0 ≤ e) :
    ∃ N : Str.{0, 0, 0} (moduli e), Models N (Tstar e) ∧
      Nonempty (Emb gvf (((heightAlgFun ℚ).smul hr).ofLE h).toStr N) := by
  choose p hp hp' using fun i : ℕ => Nat.exists_infinite_primes (i + 1)
  have (i : ℕ) : Fact (p i).Prime := ⟨hp' i⟩
  -- the ultraproduct has characteristic `0`
  have : CharZero (Ultraproduct (fun i => (heightSeq he p i).toStr) (hyperfilter ℕ)) := by
    refine charZero_of_inj_zero fun n hn => by_contra fun hn0 => ?_
    obtain ⟨i, h1, h2⟩ := (((natCast_ultraproduct_eq_zero_iff he p n).1 hn).and
      (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))).exists
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h1
    have h4 := hp i
    omega
  -- the element `2` has the height `0`
  have h2 : (GVFHeight.ultraproduct (heightSeq he p) (hyperfilter ℕ)).ht 2 = 0 := by
    obtain ⟨b, hb, hb'⟩ := GVFHeight.exists_mk_eq_aeval (H := heightSeq he p) (D := hyperfilter ℕ)
      (fun x : Empty => x.elim) (2 : MvPolynomial Empty ℤ)
    rw [map_ofNat] at hb
    have h3 := GVFHeight.tendsto_ht_mk b
    rw [hb] at h3
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun i => ?_)
    have h4 : b.eval i = (2 : AlgFun (ZMod (p i))) := by rw [hb' i, map_ofNat]
    exact ((heightSeq he p i).ht_two_eq_zero (p i) (algebraMap _ _)).symm.trans (congrArg _ h4.symm)
  exact exists_emb_of_ringHom_ultraproduct he p (Rat.castHom _)
    (GVFHeight.ht_map_rat_eq_zero _ h2 _) hr h

end P0102
