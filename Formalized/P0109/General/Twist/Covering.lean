module

public import Formalized.P0109.General.Twist.Letters
public import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# Central extensions of compact semisimple Lie groups by finite groups are coverings

Let `𝔰` be a real Lie algebra with negative definite Killing form, and let `K` be the group of its
automorphisms. This is a compact Lie group, and its identity component is an arbitrary connected
compact semisimple Lie group with trivial centre. Let `1 → Γ → E → K → 1` be a central extension of
abstract groups with a finite kernel `Γ`. We show that there are a neighbourhood `U` of `1` in `K`
and a section `σ` of the extension over `U` with `σ (g h) = σ g σ h` for all `g, h ∈ U` with
`g h ∈ U` (`exists_local_section`). So `E` is a covering group of `K`.

No topology on `E` is given, and nothing is assumed about the Lie algebra. In particular, the proof
does not use the classification, maximal tori or Weyl groups. The main steps are as follows. Fix
elements `b₁, …, b_N` of `K` with product `1`, and lifts `b̂ₖ` of them. For `x₁, …, x_N ∈ K` near
`1` the product of the `xₖ bₖ xₖ⁻¹` has the lift `∏ x̂ₖ b̂ₖ x̂ₖ⁻¹`, which does not depend on the
lifts `x̂ₖ`. Twist moves do not change this lift (`liftProd_twistMove`), and for suitable `bₖ` they
act transitively on the tuples `x` near `1` with a given product (`eventually_exists_gradMoves`). So
the lift is a function of the product.
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace P0109.Twist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : V →L[ℝ] V →L[ℝ] V} {E : Type*} [Group E] {q : E →* autGroup c}

/-- The automorphisms `exp (c (ξ k))` as elements of the automorphism group. -/
noncomputable def expsAut (hc : IsCompactBracket c) {M : ℕ} (ξ : Fin M → V) (k : Fin M) :
    autGroup c :=
  ⟨exps c ξ k, exps_mem hc ξ k⟩

/-- Lifts of the automorphism `exp (s c (grad c p))` and of `p` commute. -/
def IsMild (q : E →* autGroup c) : Prop :=
  ∀ (e f : E) (s : ℝ), ((q e : autGroup c) : (V →L[ℝ] V)ˣ) =
    expUnit (s • c (grad c ((q f : autGroup c) : (V →L[ℝ] V)ˣ))) → Commute e f

section Lift

variable (hc : IsCompactBracket c) (hq : Function.Surjective q) (hZ : q.ker ≤ Subgroup.center E)
  (hmild : IsMild q) {M : ℕ}

include hmild

/-- One twist move does not change the lift of the product. -/
theorem exists_liftProd_gradMove {b : Fin M → E} {z : Fin M → V}
    (hb : ∀ k, q (b k) = expsAut hc z k) (I : Finset (Fin M)) (s : ℝ)
    (x : Fin M → autGroup c) :
    ∃ y : Fin M → autGroup c,
      (fun k => (y k : (V →L[ℝ] V)ˣ)) = gradMove c z I s (fun k => (x k : (V →L[ℝ] V)ˣ)) ∧
        liftProd hq hZ b y = liftProd hq hZ b x := by
  have hb' : (fun k => ((q (b k) : autGroup c) : (V →L[ℝ] V)ˣ)) = exps c z :=
    funext fun k => by rw [hb k, expsAut]
  let p : autGroup c := subProd (· ∈ I) fun i => x i * q (b i) * (x i)⁻¹
  have hp : (p : (V →L[ℝ] V)ˣ) = subProd (· ∈ I) (conjs c z fun k => (x k : (V →L[ℝ] V)ˣ)) := by
    have h := map_subProd (autGroup c).subtype (· ∈ I) fun i => x i * q (b i) * (x i)⁻¹
    refine h.trans (congrArg _ (funext fun i => ?_))
    simp only [conjs, ← hb']
    rfl
  let t : autGroup c := ⟨expUnit (s • c (grad c (p : (V →L[ℝ] V)ˣ))), by
    rw [← map_smul]
    exact hc.expUnit_mem _⟩
  refine ⟨twistMove (· ∈ I) t (fun i => q (b i)) x, funext fun k => ?_,
    liftProd_twistMove hq hZ fun e f he hf => hmild e f s ?_⟩
  · have h := map_twistMove (autGroup c).subtype (· ∈ I) t (fun i => q (b i)) x k
    refine h.trans ?_
    rw [gradMove, ← hp, ← hb']
    rfl
  · rw [he, hf]

/-- Several twist moves do not change the lift of the product. -/
theorem exists_liftProd_gradMoves {b : Fin M → E} {z : Fin M → V}
    (hb : ∀ k, q (b k) = expsAut hc z k) (s : Finset (Fin M) → ℝ) (l : List (Finset (Fin M)))
    (x : Fin M → autGroup c) :
    ∃ y : Fin M → autGroup c, (fun k => (y k : (V →L[ℝ] V)ˣ)) =
        gradMoves c z s l (fun k => (x k : (V →L[ℝ] V)ˣ)) ∧
      liftProd hq hZ b y = liftProd hq hZ b x := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl, rfl⟩
  | cons I l ih =>
    obtain ⟨y, hy, hy'⟩ := exists_liftProd_gradMove hc hq hZ hmild hb I (s I) x
    obtain ⟨y', hy₁, hy₂⟩ := ih y
    exact ⟨y', by rw [hy₁, gradMoves, hy], hy₂.trans hy'⟩

omit hmild in
theorem coe_map_liftProd {b : Fin M → E} {z : Fin M → V} (hb : ∀ k, q (b k) = expsAut hc z k)
    (ξ : Fin M → V) : ((q (liftProd hq hZ b (expsAut hc ξ)) : autGroup c) : (V →L[ℝ] V)ˣ) =
      prodAt c z (exps c ξ) := by
  rw [map_liftProd, prodAt, ← Subgroup.subtype_apply, map_list_prod, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun k => ?_)
  simp only [Function.comp_apply, hb, conjs]
  rfl

/-- If two tuples near `1` have the same product, then the products have the same lift. -/
theorem eventually_liftProd_eq {b : Fin M → E} {z : Fin M → V}
    (hb : ∀ k, q (b k) = expsAut hc z k) (hz : IsSpanning c z) :
    ∀ᶠ p : (Fin M → V) × (Fin M → V) in 𝓝 0,
      q (liftProd hq hZ b (expsAut hc p.1)) = q (liftProd hq hZ b (expsAut hc p.2)) →
        liftProd hq hZ b (expsAut hc p.1) = liftProd hq hZ b (expsAut hc p.2) := by
  have h : Tendsto (fun p : (Fin M → V) × (Fin M → V) => (((c, p.1), p.2) :
      ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × (Fin M → V))) (𝓝 0) (𝓝 ((c, 0), 0)) := by
    have h : Continuous fun p : (Fin M → V) × (Fin M → V) => (((c, p.1), p.2) :
      ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × (Fin M → V)) := by fun_prop
    exact h.tendsto 0
  filter_upwards [h.eventually (eventually_exists_gradMoves hc hz)] with p hp hpq
  obtain ⟨s, hs⟩ := hp hc (by
    rw [← coe_map_liftProd hc hq hZ hb, ← coe_map_liftProd hc hq hZ hb, hpq])
  obtain ⟨y, hy, hy'⟩ := exists_liftProd_gradMoves hc hq hZ hmild hb s Finset.univ.toList
    (expsAut hc p.1)
  have h₁ : y = expsAut hc p.2 := funext fun k => Subtype.ext (congrFun (hy.trans hs) k)
  rw [← hy', h₁]

end Lift

section Append

variable {G : Type*} [Group G] {q : E →* G} (hq : Function.Surjective q)
  (hZ : q.ker ≤ Subgroup.center E)

theorem liftProd_append {M N : ℕ} (b : Fin M → E) (b' : Fin N → E) (x : Fin M → G)
    (x' : Fin N → G) : liftProd hq hZ (Fin.append b b') (Fin.append x x') =
      liftProd hq hZ b x * liftProd hq hZ b' x' := by
  have h : (fun i => centralConj hq hZ (Fin.append x x' i) (Fin.append b b' i)) =
      Fin.append (fun i => centralConj hq hZ (x i) (b i))
        fun i => centralConj hq hZ (x' i) (b' i) := by
    ext1 k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [liftProd, h, List.ofFn_fin_append, List.prod_append]
  rfl

theorem expsAut_append (hc : IsCompactBracket c) {M N : ℕ} (ξ : Fin M → V) (ξ' : Fin N → V) :
    expsAut hc (Fin.append ξ ξ') = Fin.append (expsAut hc ξ) (expsAut hc ξ') := by
  ext1 k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [Fin.append_left]
    exact Subtype.ext (by simp only [expsAut, exps, Fin.append_left])
  · rw [Fin.append_right]
    exact Subtype.ext (by simp only [expsAut, exps, Fin.append_right])

theorem continuous_append {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {M N : ℕ}
    {f : X → Fin M → Y} {g : X → Fin N → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => Fin.append (f x) (g x) := by
  refine continuous_pi fun k => ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using continuous_pi_iff.1 hf k
  · simpa only [Fin.append_right] using continuous_pi_iff.1 hg k

end Append

/-- **A local section.** Let `q : E → K` be a central extension of the automorphism group `K` of a
compact Lie algebra, such that lifts of `exp (s c (grad c p))` and of `p` commute for all `p ∈ K`
and `s ∈ ℝ`. Then there is a section of `q` over a neighbourhood of `1` that is a local
homomorphism. -/
theorem exists_local_section_of_isMild (hc : IsCompactBracket c) (hq : Function.Surjective q)
    (hZ : q.ker ≤ Subgroup.center E) (hmild : IsMild q) :
    ∃ U ∈ 𝓝 (1 : autGroup c), ∃ σ : autGroup c → E, (∀ g ∈ U, q (σ g) = g) ∧
      ∀ g ∈ U, ∀ h ∈ U, g * h ∈ U → σ (g * h) = σ g * σ h := by
  obtain ⟨N, z, hone, hrange, hspan⟩ := exists_isSpanning hc
  choose b hb using fun k => hq (expsAut hc z k)
  let L : (Fin N → V) → E := fun ξ => liftProd hq hZ b (expsAut hc ξ)
  -- The product of two lifts is a function of its image.
  have h₁ : ∃ ε > 0, ∀ ξ₁ ξ₂ ξ₃ ξ₄ : Fin N → V, ‖ξ₁‖ < ε → ‖ξ₂‖ < ε → ‖ξ₃‖ < ε → ‖ξ₄‖ < ε →
      q (L ξ₁ * L ξ₂) = q (L ξ₃ * L ξ₄) → L ξ₁ * L ξ₂ = L ξ₃ * L ξ₄ := by
    have hb' : ∀ k, q (Fin.append b b k) = expsAut hc (Fin.append z z) k := fun k => by
      rw [expsAut_append]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [Fin.append_left, Fin.append_left, hb]
      · rw [Fin.append_right, Fin.append_right, hb]
    have hT : Tendsto (fun r : ((Fin N → V) × (Fin N → V)) × ((Fin N → V) × (Fin N → V)) =>
        (Fin.append r.1.1 r.1.2, Fin.append r.2.1 r.2.2)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun r : ((Fin N → V) × (Fin N → V)) × ((Fin N → V) × (Fin N → V)) =>
          (Fin.append r.1.1 r.1.2, Fin.append r.2.1 r.2.2) :=
        (continuous_append (by fun_prop) (by fun_prop)).prodMk
          (continuous_append (by fun_prop) (by fun_prop))
      have h₀ : (Fin.append (0 : Fin N → V) (0 : Fin N → V)) = 0 := by
        ext1 k
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · rw [Fin.append_left]
          rfl
        · rw [Fin.append_right]
          rfl
      have h' := h.tendsto 0
      simp only [Prod.fst_zero, Prod.snd_zero, h₀] at h'
      exact h'
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (hT.eventually (eventually_liftProd_eq hc hq hZ hmild hb' hspan))
    refine ⟨ε, hε, fun ξ₁ ξ₂ ξ₃ ξ₄ e₁ e₂ e₃ e₄ => ?_⟩
    have h₂ := h (y := ((ξ₁, ξ₂), (ξ₃, ξ₄))) (by
      rw [dist_zero_right]
      exact max_lt (max_lt e₁ e₂) (max_lt e₃ e₄))
    simpa only [expsAut_append, liftProd_append] using h₂
  obtain ⟨ε, hε, h₁⟩ := h₁
  -- The products of small tuples fill a neighbourhood `U` of `1`.
  let U : Set (autGroup c) := {g | ∃ ξ : Fin N → V, ‖ξ‖ < ε ∧ q (L ξ) = g}
  have hU : U ∈ 𝓝 1 := by
    have h : Tendsto (fun g : autGroup c => (c, ((g : (V →L[ℝ] V)ˣ) : V →L[ℝ] V))) (𝓝 1)
        (𝓝 (c, 1)) := by
      have h : Continuous fun g : autGroup c => (c, ((g : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) :=
        continuous_const.prodMk (Units.continuous_val.comp continuous_subtypeVal)
      exact h.tendsto 1
    filter_upwards [h.eventually (eventually_exists_prodAt hc hone hrange
      (Metric.ball_mem_nhds 0 hε))] with g hg
    obtain ⟨ξ, hξ, h⟩ := hg hc g g.2 rfl
    refine ⟨ξ, by simpa using hξ, Subtype.ext ?_⟩
    rw [← h]
    exact coe_map_liftProd hc hq hZ hb ξ
  -- The lift at `0` is central.
  have h0 : q (L 0) = 1 := Subtype.ext (by
    refine (coe_map_liftProd hc hq hZ hb 0).trans ?_
    rw [exps_zero, prodAt, conjs_one, hone]
    rfl)
  have hcent : ∀ e, e * L 0 = L 0 * e := Subgroup.mem_center_iff.1 (hZ h0)
  choose! ξ hξ hξ' using fun (g : autGroup c) (hg : g ∈ U) => hg
  refine ⟨U, hU, fun g => (L 0)⁻¹ * L (ξ g), fun g hg => ?_, fun g hg h hh hgh => ?_⟩
  · rw [map_mul, map_inv, h0, inv_one, one_mul, hξ' g hg]
  · have h₂ := h₁ (ξ g) (ξ h) (ξ (g * h)) 0 (hξ g hg) (hξ h hh) (hξ _ hgh) (by simpa using hε) (by
      rw [map_mul, map_mul, hξ' g hg, hξ' h hh, hξ' _ hgh, h0, mul_one])
    have h₃ : (L 0)⁻¹ * L (ξ g) * ((L 0)⁻¹ * L (ξ h)) =
        (L 0)⁻¹ * ((L 0)⁻¹ * (L (ξ g) * L (ξ h))) := by
      have h₄ : L (ξ g) * (L 0)⁻¹ = (L 0)⁻¹ * L (ξ g) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, hcent, inv_mul_cancel_left]
      rw [mul_assoc, ← mul_assoc (L (ξ g)), h₄, mul_assoc]
    rw [h₃, h₂, hcent, inv_mul_cancel_left]

/-- Let `1 → Γ → E → G → 1` be a central extension with a finite group `Γ` of order `m`. If `t'` and
`p` commute in `G`, then lifts of `t' ^ m` and `p` commute in `E`. -/
theorem commute_of_pow_card {G Γ : Type*} [Group G] [Group Γ] (S : GroupExtension Γ E G)
    (hS : S.inl.range ≤ Subgroup.center E) {e f : E} {t' : G}
    (h : Commute t' (S.rightHom f)) (he : S.rightHom e = t' ^ Nat.card Γ) : Commute e f := by
  have hker : ∀ g, S.rightHom g = 1 → ∃ γ, S.inl γ = g := fun g hg => by
    have h : g ∈ S.rightHom.ker := hg
    rwa [← S.range_inl_eq_ker_rightHom] at h
  obtain ⟨e', rfl⟩ := S.rightHom_surjective t'
  -- The commutator of `e'` and `f` is an element of `Γ`.
  obtain ⟨γ, hγ⟩ := hker (e' * f * e'⁻¹ * f⁻¹) (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h.eq, mul_inv_cancel_right, mul_inv_cancel])
  have hcent : ∀ (γ : Γ) (g : E), g * S.inl γ = S.inl γ * g := fun γ =>
    Subgroup.mem_center_iff.1 (hS ⟨γ, rfl⟩)
  have h₁ : ∀ n : ℕ, e' ^ n * f = S.inl (γ ^ n) * (f * e' ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₂ : e' * f = S.inl γ * (f * e') := by rw [hγ]; group
      rw [pow_succ, mul_assoc, h₂, ← mul_assoc, hcent, mul_assoc, ← mul_assoc (e' ^ n), ih,
        pow_succ', map_mul]
      simp only [mul_assoc]
  have h₂ : Commute (e' ^ Nat.card Γ) f := by
    have h₃ := h₁ (Nat.card Γ)
    rwa [pow_card_eq_one', map_one, one_mul] at h₃
  obtain ⟨γ', hγ'⟩ := hker (e * (e' ^ Nat.card Γ)⁻¹) (by
    rw [map_mul, map_inv, map_pow, he, mul_inv_cancel])
  have h₃ : e = S.inl γ' * e' ^ Nat.card Γ := by rw [hγ', inv_mul_cancel_right]
  rw [h₃]
  exact Commute.mul_left (hcent γ' f).symm h₂

/-- **Every abstract central extension of the automorphism group of a compact Lie algebra by a
finite group is a covering.** Let `K` be the group of the automorphisms of a real Lie algebra with
negative definite Killing form, and let `1 → Γ → E → K → 1` be a central extension of abstract
groups with a finite group `Γ`. Then there are a neighbourhood `U` of `1` in `K` and a map
`σ : K → E` such that `σ g` is a lift of `g` for all `g ∈ U`, and `σ (g h) = σ g σ h` for all
`g, h ∈ U` with `g h ∈ U`. -/
theorem exists_local_section (hc : IsCompactBracket c) {Γ : Type*} [Group Γ] [Finite Γ]
    (S : GroupExtension Γ E (autGroup c)) (hS : S.inl.range ≤ Subgroup.center E) :
    ∃ U ∈ 𝓝 (1 : autGroup c), ∃ σ : autGroup c → E, (∀ g ∈ U, S.rightHom (σ g) = g) ∧
      ∀ g ∈ U, ∀ h ∈ U, g * h ∈ U → σ (g * h) = σ g * σ h := by
  have hZ : S.rightHom.ker ≤ Subgroup.center E := S.range_inl_eq_ker_rightHom ▸ hS
  refine exists_local_section_of_isMild hc S.rightHom_surjective hZ fun e f s he => ?_
  -- The automorphism `exp (s c w)` is a power of `exp ((s / m) c w)`, which commutes with `p`.
  set w := grad c ((S.rightHom f : autGroup c) : (V →L[ℝ] V)ˣ) with hw
  have hm : (Nat.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let t' : autGroup c := ⟨expUnit ((s / Nat.card Γ) • c w), by
    rw [← map_smul]
    exact hc.expUnit_mem _⟩
  refine commute_of_pow_card S hS (t' := t')
    (Subtype.ext (commute_expUnit_grad (S.rightHom f).2 hc _).eq) (Subtype.ext ?_)
  rw [he, SubmonoidClass.coe_pow, ← expUnit_natCast_smul, smul_smul, mul_div_cancel₀ _ hm]

end P0109.Twist
