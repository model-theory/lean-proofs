module

public import Formalized.Common.GenericJets.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Solutions of polynomial equations that move along a vector field

Let `F a` be polynomials in the coordinates of `n` points and a parameter `X`, and suppose that a
polynomial vector field `(X, q)' = (lam0, lam)` satisfies the identities

    lam0 * ∂(F a)/∂X + ∑ l, lam l * dtot l (F a) = ∑ b, mul a b * F b.

Along a solution of the differential equation the values of the `F a` satisfy a homogeneous linear
differential equation. So they are zero if they are zero at the start. In this way one obtains new
zeros of the `F a` near a given one: other zeros for the same `X` if `lam0 = 0` and the vector field
is not zero at the given point, and zeros for all `X'` near `X` if `lam0` is not zero there.

This is proved first for real numbers (`exists_flow_real`), with the theorem of Picard and Lindelöf.
Then it is transferred to the hyperreal numbers. Let `φ` be a homomorphism from the ring `k` of the
coefficients to `ℝ*`. The homomorphism `Flow.toGerm φ` maps a polynomial over `k` to the class of a
sequence of real polynomials: a constant `a` with `φ a = [c m]` is mapped to `[C (c m)]`, and a
variable to itself. We say that this sequence *represents* the polynomial (`Flow.Represents`).

* The homomorphism commutes with the derivations `∂/∂X` and `dtot l`. So the identities above hold
  for almost all members of the representing sequences (`Flow.eventually_real`).
* The value of a polynomial at a hyperreal point `[x m]` is the class of the values at the `x m` of
  the real polynomials that represent it (`Flow.Represents.jeval_eq`).

So the statements for real numbers can be applied for almost all `m`.
-/

@[expose] public section

open Filter Set Topology

namespace GenericJets

/-! ### The flow for real numbers -/

namespace Flow

variable {J : Type} (D : JetData J)

/-- In the interior of the interval the function `D.f j (i + 1)` is the derivative of `D.f j i`. -/
theorem hasDerivAt_f {j : J} (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (D.a j : ℝ) (D.b j)) :
    HasDerivAt (D.f j i) (D.f j (i + 1) x) x :=
  (D.hasDerivWithinAt j i x (Ioo_subset_Ioc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- The functions `D.f j i` are continuously differentiable in the interior of the interval. -/
theorem contDiffAt_f {j : J} (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (D.a j : ℝ) (D.b j)) :
    ContDiffAt ℝ 1 (D.f j i) x := by
  refine contDiffAt_one_iff.2 ⟨fun y => ContinuousLinearMap.toSpanSingleton ℝ (D.f j (i + 1) y),
    Ioo (D.a j : ℝ) (D.b j), isOpen_Ioo.mem_nhds hx, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (hasDerivAt_f D (i + 1) hy).continuousAt).continuousWithinAt
  · exact (hasDerivAt_f D i hy).hasFDerivAt

variable {n : ℕ} (idx : Fin n → J)

/-- The value of a polynomial at real points in the interior of the intervals is a continuously
differentiable function of the parameter and the points. -/
theorem contDiffAt_jeval {X : ℝ} {q : Fin n → ℝ}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l))) (G : MvPolynomial (JVar n) ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × (Fin n → ℝ) => jeval (RingHom.id ℝ) D.f idx p.1 p.2 G) (X, q) := by
  have h2 : ∀ l, ContDiffAt ℝ 1 (fun p : ℝ × (Fin n → ℝ) => p.2 l) (X, q) := fun l => by fun_prop
  induction G using MvPolynomial.induction_on with
  | C a => simpa [jeval] using contDiffAt_const
  | add G H hG hH => simpa only [map_add] using hG.add hH
  | mul_X G v hG =>
    simp only [map_mul]
    refine hG.mul ?_
    match v with
    | none => simpa [jeval, jval] using contDiffAt_fst
    | some (l, 0) => simpa [jeval, jval] using h2 l
    | some (l, i + 1) =>
      simpa [jeval, jval] using! ContDiffAt.comp (X, q) (contDiffAt_f D i (hq l)) (h2 l)

/-- The chain rule for the value of a polynomial along a curve. -/
theorem hasDerivAt_jeval {α : ℝ → ℝ} {β : ℝ → Fin n → ℝ} {t α' : ℝ} {β' : Fin n → ℝ}
    (hα : HasDerivAt α α' t) (hβ : ∀ l, HasDerivAt (fun s => β s l) (β' l) t)
    (hmem : ∀ l, β t l ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l))) (G : MvPolynomial (JVar n) ℝ) :
    HasDerivAt (fun s => jeval (RingHom.id ℝ) D.f idx (α s) (β s) G)
      (α' * jeval (RingHom.id ℝ) D.f idx (α t) (β t) (MvPolynomial.pderiv none G) +
        ∑ l, β' l * jeval (RingHom.id ℝ) D.f idx (α t) (β t) (dtot ℝ l G)) t := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa [jeval] using hasDerivAt_const t a
  | add G H hG hH =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    convert hG.add hH using 1
    ring
  | mul_X G v hG =>
    have hv : HasDerivAt (fun s => jeval (RingHom.id ℝ) D.f idx (α s) (β s) (.X v))
        (α' * jeval (RingHom.id ℝ) D.f idx (α t) (β t) (MvPolynomial.pderiv none (.X v)) +
          ∑ l, β' l * jeval (RingHom.id ℝ) D.f idx (α t) (β t) (dtot ℝ l (.X v))) t := by
      match v with
      | none => simpa [jeval, jval, dtot, MvPolynomial.pderiv_X] using hα
      | some (m, 0) => simpa [jeval, jval, dtot, MvPolynomial.pderiv_X, apply_ite] using hβ m
      | some (m, i + 1) =>
        simpa [jeval, jval, dtot, MvPolynomial.pderiv_X, apply_ite, mul_comm] using!
          (hasDerivAt_f D i (hmem m)).comp t (hβ m)
    have h1 : ∀ (u w : Fin n → ℝ) (a b : ℝ), ∑ l, β' l * (a * u l + b * w l) =
        a * ∑ l, β' l * u l + b * ∑ l, β' l * w l := fun u w a b => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    rw [h1]
    convert hG.fun_mul hv using 1
    ring

/-- A solution of a homogeneous linear differential equation with continuous coefficients that is
zero at the start is zero. -/
theorem eventually_eq_zero {r : ℕ} {g : ℝ → Fin r → ℝ} {M : ℝ → Fin r → Fin r → ℝ}
    (hM : ∀ a b, ContinuousAt (fun t => M t a b) 0)
    (hg : ∀ᶠ t in 𝓝 0, ∀ a, HasDerivAt (fun s => g s a) (∑ b, M t a b * g t b) t)
    (h0 : g 0 = 0) : ∀ᶠ t in 𝓝 0, g t = 0 := by
  let L : ℝ → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun t => ∑ a, ∑ b, M t a b •
    (ContinuousLinearMap.single ℝ (fun _ => ℝ) a ∘L ContinuousLinearMap.proj b)
  have hL : ∀ t y a, L t y a = ∑ b, M t a b * y b := fun t y a => by
    simp [L, Pi.single_apply]
  have h1 : ContinuousAt L 0 := by fun_prop
  have h2 : ∀ᶠ t in 𝓝 0, LipschitzOnWith (‖L 0‖₊ + 1) (L t) univ :=
    (h1.nnNorm.eventually_lt continuousAt_const (lt_add_one _)).mono fun t ht =>
      ((L t).lipschitzWith.weaken ht.le).lipschitzOnWith
  refine ODE_solution_unique_of_eventually (v := fun t => L t) (g := fun _ => 0) h2
    (hg.mono fun t ht => ⟨hasDerivAt_pi.2 fun a => ?_, mem_univ _⟩)
    (.of_forall fun t => ⟨by simpa using hasDerivAt_const t _, mem_univ _⟩) h0
  rw [hL]
  exact ht a

end Flow

variable {J : Type} (D : JetData J)

open Flow in
/-- The flow for real numbers: a curve of zeros through a given zero. -/
theorem exists_flow_real {n : ℕ} (idx : Fin n → J) {r : ℕ} (F : Fin r → MvPolynomial (JVar n) ℝ)
    (lam0 : MvPolynomial (JVar n) ℝ) (lam : Fin n → MvPolynomial (JVar n) ℝ)
    (mul : Fin r → Fin r → MvPolynomial (JVar n) ℝ)
    (hflow : ∀ a, lam0 * MvPolynomial.pderiv none (F a) + ∑ l, lam l * dtot ℝ l (F a) =
      ∑ b, mul a b * F b) {X : ℝ} {q : Fin n → ℝ}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l)))
    (hF : ∀ a, jeval (RingHom.id ℝ) D.f idx X q (F a) = 0) :
    ∃ (ε : ℝ) (α : ℝ → ℝ) (β : ℝ → Fin n → ℝ), 0 < ε ∧ α 0 = X ∧ β 0 = q ∧
      (∀ t ∈ Ioo (-ε) ε, HasDerivAt α (jeval (RingHom.id ℝ) D.f idx (α t) (β t) lam0) t) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ l,
        HasDerivAt (fun t => β t l) (jeval (RingHom.id ℝ) D.f idx (α t) (β t) (lam l)) t) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ a, jeval (RingHom.id ℝ) D.f idx (α t) (β t) (F a) = 0 := by
  -- The solution `γ` of the differential equation near `0`.
  let v : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p =>
    (jeval (RingHom.id ℝ) D.f idx p.1 p.2 lam0,
      fun l => jeval (RingHom.id ℝ) D.f idx p.1 p.2 (lam l))
  have hv : ContDiffAt ℝ 1 v (X, q) := (contDiffAt_jeval D idx hq lam0).prodMk
    (contDiffAt_pi.2 fun l => contDiffAt_jeval D idx hq (lam l))
  obtain ⟨γ, hγ0, ε, hε, hγ⟩ :=
    hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h1 : ∀ᶠ t in 𝓝 0, HasDerivAt γ (v (γ t)) t :=
    mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hγ
  have hα : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => (γ t).1)
      (jeval (RingHom.id ℝ) D.f idx (γ t).1 (γ t).2 lam0) t := h1.mono fun t ht => ht.fst
  have hβ : ∀ᶠ t in 𝓝 0, ∀ l, HasDerivAt (fun t => (γ t).2 l)
      (jeval (RingHom.id ℝ) D.f idx (γ t).1 (γ t).2 (lam l)) t :=
    h1.mono fun t ht => hasDerivAt_pi.1 ht.snd
  -- The points stay in the interior of the intervals.
  have h2 : ∀ᶠ t in 𝓝 0, ∀ l, (γ t).2 l ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l)) :=
    eventually_all.2 fun l => (hβ.self_of_nhds l).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (by simpa [hγ0] using hq l))
  -- The values of the `F a` satisfy a homogeneous linear differential equation.
  have h3 : ∀ᶠ t in 𝓝 0, (fun a => jeval (RingHom.id ℝ) D.f idx (γ t).1 (γ t).2 (F a)) = 0 := by
    refine eventually_eq_zero
      (M := fun t a b => jeval (RingHom.id ℝ) D.f idx (γ t).1 (γ t).2 (mul a b)) (fun a b => ?_) ?_
      (funext fun a => by simpa [hγ0] using hF a)
    · exact (hasDerivAt_jeval D idx hα.self_of_nhds hβ.self_of_nhds h2.self_of_nhds _).continuousAt
    · filter_upwards [hα, hβ, h2] with t ha hb hc a
      convert hasDerivAt_jeval D idx ha hb hc (F a) using 1
      simpa using (congrArg (jeval (RingHom.id ℝ) D.f idx (γ t).1 (γ t).2) (hflow a)).symm
  obtain ⟨ε', hε', h4⟩ := Metric.eventually_nhds_iff.1 (hα.and (hβ.and h3))
  have h5 : ∀ t ∈ Ioo (-ε') ε', dist t 0 < ε' := fun t ht => by simpa [abs_lt] using ht
  exact ⟨ε', fun t => (γ t).1, fun t => (γ t).2, hε', by simp [hγ0], by simp [hγ0],
    fun t ht => (h4 (h5 t ht)).1, fun t ht => (h4 (h5 t ht)).2.1,
    fun t ht a => congrFun (h4 (h5 t ht)).2.2 a⟩

/-- The statement of `exists_ne_zero_of_flow` for real numbers. If the component `lam l₀` of the
vector field is not zero at `(X, q)`, then the new zero differs from `q` in the coordinate `l₀`. -/
theorem exists_ne_zero_real {n : ℕ} (idx : Fin n → J) {r : ℕ}
    (F : Fin r → MvPolynomial (JVar n) ℝ) (lam : Fin n → MvPolynomial (JVar n) ℝ)
    (mul : Fin r → Fin r → MvPolynomial (JVar n) ℝ)
    (hflow : ∀ a, ∑ l, lam l * dtot ℝ l (F a) = ∑ b, mul a b * F b) {X : ℝ} {q : Fin n → ℝ}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l)))
    (hF : ∀ a, jeval (RingHom.id ℝ) D.f idx X q (F a) = 0) {l₀ : Fin n}
    (hlam : jeval (RingHom.id ℝ) D.f idx X q (lam l₀) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q' : Fin n → ℝ, q' l₀ ≠ q l₀ ∧ (∀ l, |q' l - q l| < δ) ∧
      ∀ a, jeval (RingHom.id ℝ) D.f idx X q' (F a) = 0 := by
  obtain ⟨ε, α, β, hε, rfl, rfl, hα, hβ, hz⟩ :=
    exists_flow_real D idx F 0 lam mul (by simpa using hflow) hq hF
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h1 : ∀ t ∈ Ioo (-ε) ε, α t = α 0 := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hα s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by simpa using (hα s hs).deriv) ht h0
  have h2 : ∀ᶠ t in 𝓝 0, t ∈ Ioo (-ε) ε ∧ ∀ l, |β t l - β 0 l| < δ :=
    (eventually_mem_set.2 (Ioo_mem_nhds h0.1 h0.2)).and (eventually_all.2 fun l =>
      (hβ 0 h0 l).continuousAt.eventually (Metric.ball_mem_nhds _ hδ))
  obtain ⟨t, ht1, ht2, ht3⟩ :=
    (((hβ 0 h0 l₀).eventually_ne hlam).and (h2.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨β t, ht1, ht3, fun a => by rw [← h1 t ht2]; exact hz t ht2 a⟩

open Flow in
/-- The statement of `exists_zero_of_flow` for real numbers. -/
theorem exists_zero_real {n : ℕ} (idx : Fin n → J) {r : ℕ} (F : Fin r → MvPolynomial (JVar n) ℝ)
    (lam0 : MvPolynomial (JVar n) ℝ) (lam : Fin n → MvPolynomial (JVar n) ℝ)
    (mul : Fin r → Fin r → MvPolynomial (JVar n) ℝ)
    (hflow : ∀ a, lam0 * MvPolynomial.pderiv none (F a) + ∑ l, lam l * dtot ℝ l (F a) =
      ∑ b, mul a b * F b) {X : ℝ} {q : Fin n → ℝ}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l)))
    (hF : ∀ a, jeval (RingHom.id ℝ) D.f idx X q (F a) = 0)
    (hlam : jeval (RingHom.id ℝ) D.f idx X q lam0 ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ X' : ℝ, |X' - X| < η → ∃ q' : Fin n → ℝ, (∀ l, |q' l - q l| < δ) ∧
      ∀ a, jeval (RingHom.id ℝ) D.f idx X' q' (F a) = 0 := by
  obtain ⟨ε, α, β, hε, rfl, rfl, hα, hβ, hz⟩ := exists_flow_real D idx F lam0 lam mul hflow hq hF
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h1 : HasStrictDerivAt α (jeval (RingHom.id ℝ) D.f idx (α 0) (β 0) lam0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (mem_of_superset (Ioo_mem_nhds h0.1 h0.2) hα)
      (hasDerivAt_jeval D idx (hα 0 h0) (hβ 0 h0) hq lam0).continuousAt
  have h2 : ∀ᶠ t in 𝓝 0, t ∈ Ioo (-ε) ε ∧ ∀ l, |β t l - β 0 l| < δ :=
    (eventually_mem_set.2 (Ioo_mem_nhds h0.1 h0.2)).and (eventually_all.2 fun l =>
      (hβ 0 h0 l).continuousAt.eventually (Metric.ball_mem_nhds _ hδ))
  have h3 : α '' {t | t ∈ Ioo (-ε) ε ∧ ∀ l, |β t l - β 0 l| < δ} ∈ 𝓝 (α 0) := by
    rw [← h1.map_nhds_eq hlam]
    exact image_mem_map h2
  obtain ⟨η, hη, h4⟩ := Metric.mem_nhds_iff.1 h3
  refine ⟨η, hη, fun X' hX' => ?_⟩
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := h4 (show X' ∈ Metric.ball (α 0) η from hX')
  exact ⟨β t, ht2, hz t ht1⟩

/-! ### Sequences of real polynomials that represent a polynomial -/

namespace Flow

/-- Germs of sequences of real polynomials. -/
abbrev PolyGerm (n : ℕ) : Type := (hyperfilter ℕ : Filter ℕ).Germ (MvPolynomial (JVar n) ℝ)

/-- A hyperreal number as a germ of a sequence of constant polynomials. -/
noncomputable def constGerm (n : ℕ) : ℝ* →+* PolyGerm n where
  toFun := Germ.map MvPolynomial.C
  map_one' := congrArg Germ.ofFun (funext fun _ => map_one MvPolynomial.C)
  map_zero' := congrArg Germ.ofFun (funext fun _ => map_zero MvPolynomial.C)
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ =>
    congrArg Germ.ofFun (funext fun _ => map_mul MvPolynomial.C _ _)
  map_add' x y := Germ.inductionOn₂ x y fun _ _ =>
    congrArg Germ.ofFun (funext fun _ => map_add MvPolynomial.C _ _)

variable {n : ℕ} {k : Type*} [CommRing k] (φ : k →+* ℝ*)

/-- A polynomial with coefficients in `k` as a germ of a sequence of real polynomials. -/
noncomputable def toGerm : MvPolynomial (JVar n) k →+* PolyGerm n :=
  MvPolynomial.eval₂Hom ((constGerm n).comp φ) fun v =>
    Germ.ofFun fun _ => (MvPolynomial.X v : MvPolynomial (JVar n) ℝ)

/-- The sequence `P` of real polynomials represents the polynomial `G` with coefficients in `k`. -/
def Represents (G : MvPolynomial (JVar n) k) (P : ℕ → MvPolynomial (JVar n) ℝ) : Prop :=
  toGerm φ G = Germ.ofFun P

theorem exists_represents (G : MvPolynomial (JVar n) k) : ∃ P, Represents φ G P :=
  Germ.inductionOn (p := fun x => ∃ P, x = Germ.ofFun P) (toGerm φ G) fun P => ⟨P, rfl⟩

theorem represents_C {a : k} {c : ℕ → ℝ} (h : φ a = Hyperreal.ofSeq c) :
    Represents φ (.C a : MvPolynomial (JVar n) k) fun m => .C (c m) := by
  rw [Represents, toGerm, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply, h]
  rfl

theorem represents_X (v : JVar n) : Represents φ (.X v) fun _ => .X v :=
  MvPolynomial.eval₂_X _ _ v

variable {φ} {G H : MvPolynomial (JVar n) k} {P Q : ℕ → MvPolynomial (JVar n) ℝ}

/-- Two sequences that represent the same polynomial agree almost everywhere. -/
theorem Represents.eventually_eq (hP : Represents φ G P) (hQ : Represents φ G Q) :
    ∀ᶠ m in hyperfilter ℕ, P m = Q m :=
  Germ.coe_eq.1 (hP.symm.trans hQ)

theorem Represents.congr (hP : Represents φ G P) (h : ∀ᶠ m in hyperfilter ℕ, P m = Q m) :
    Represents φ G Q :=
  hP.trans (Germ.coe_eq.2 h)

theorem Represents.add (hG : Represents φ G P) (hH : Represents φ H Q) :
    Represents φ (G + H) fun m => P m + Q m := by
  rw [Represents, map_add, hG, hH]
  rfl

theorem Represents.mul (hG : Represents φ G P) (hH : Represents φ H Q) :
    Represents φ (G * H) fun m => P m * Q m := by
  rw [Represents, map_mul, hG, hH]
  rfl

theorem represents_zero : Represents φ (0 : MvPolynomial (JVar n) k) fun _ => 0 :=
  map_zero _

theorem represents_one : Represents φ (1 : MvPolynomial (JVar n) k) fun _ => 1 :=
  map_one _

theorem represents_sum {ι : Type*} (s : Finset ι) {G : ι → MvPolynomial (JVar n) k}
    {P : ι → ℕ → MvPolynomial (JVar n) ℝ} (h : ∀ i, Represents φ (G i) (P i)) :
    Represents φ (∑ i ∈ s, G i) fun m => ∑ i ∈ s, P i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using represents_zero
  | insert i s hi hs => simpa only [Finset.sum_insert hi] using (h i).add hs

/-- A derivation `d` that is given on the variables by the same polynomials as the derivation `d'`
of the real polynomials is represented by `d'`. -/
theorem Represents.derivation {d : Derivation k (MvPolynomial (JVar n) k) (MvPolynomial (JVar n) k)}
    {d' : Derivation ℝ (MvPolynomial (JVar n) ℝ) (MvPolynomial (JVar n) ℝ)}
    (h : ∀ v, Represents φ (d (.X v)) fun _ => d' (.X v)) (hG : Represents φ G P) :
    Represents φ (d G) fun m => d' (P m) := by
  suffices h1 : ∃ Q, Represents φ G Q ∧ Represents φ (d G) fun m => d' (Q m) by
    obtain ⟨Q, hQ, h2⟩ := h1
    exact h2.congr ((hQ.eventually_eq hG).mono fun m hm => by rw [hm])
  clear hG
  induction G using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc⟩ := Hyperreal.ofSeq_surjective (φ a)
    exact ⟨_, represents_C φ hc.symm, by simpa using represents_zero⟩
  | add G H hG hH =>
    obtain ⟨P, hP, hP'⟩ := hG
    obtain ⟨Q, hQ, hQ'⟩ := hH
    exact ⟨_, hP.add hQ, by simpa only [map_add] using hP'.add hQ'⟩
  | mul_X G v hG =>
    obtain ⟨P, hP, hP'⟩ := hG
    refine ⟨_, hP.mul (represents_X φ v), ?_⟩
    simpa only [Derivation.leibniz, smul_eq_mul] using
      (hP.mul (h v)).add ((represents_X φ v).mul hP')

theorem Represents.map_pderiv (hG : Represents φ G P) :
    Represents φ (MvPolynomial.pderiv none G) fun m => MvPolynomial.pderiv none (P m) := by
  refine hG.derivation fun v => ?_
  match v with
  | none => simpa only [MvPolynomial.pderiv_X_self] using represents_one
  | some v => simpa only [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none v)] using represents_zero

theorem Represents.map_dtot (hG : Represents φ G P) (l : Fin n) :
    Represents φ (dtot k l G) fun m => dtot ℝ l (P m) := by
  refine hG.derivation fun v => ?_
  simp only [dtot, MvPolynomial.mkDerivation_X]
  match v with
  | none => exact represents_zero
  | some (m, i) =>
    dsimp only
    split_ifs
    exacts [represents_one, represents_X φ _, represents_zero]

/-- The value of a polynomial at classes of sequences. -/
theorem Represents.jeval_eq {J : Type} (D : JetData J) (idx : Fin n → J) (x : ℕ → ℝ)
    (u : Fin n → ℕ → ℝ) (hG : Represents φ G P) :
    jeval φ D.F idx (Hyperreal.ofSeq x) (fun l => Hyperreal.ofSeq (u l)) G =
      Hyperreal.ofSeq fun m => jeval (RingHom.id ℝ) D.f idx (x m) (fun l => u l m) (P m) := by
  suffices h1 : ∃ Q, Represents φ G Q ∧ jeval φ D.F idx (.ofSeq x) (fun l => .ofSeq (u l)) G =
      .ofSeq fun m => jeval (RingHom.id ℝ) D.f idx (x m) (fun l => u l m) (Q m) by
    obtain ⟨Q, hQ, h2⟩ := h1
    exact h2.trans (Germ.coe_eq.2 ((hQ.eventually_eq hG).mono fun m hm => by simp only [hm]))
  clear hG
  induction G using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc⟩ := Hyperreal.ofSeq_surjective (φ a)
    exact ⟨_, represents_C φ hc.symm, by simp [jeval, hc]⟩
  | add G H hG hH =>
    obtain ⟨P, hP, hP'⟩ := hG
    obtain ⟨Q, hQ, hQ'⟩ := hH
    refine ⟨_, hP.add hQ, ?_⟩
    simp only [map_add, hP', hQ']
    rfl
  | mul_X G v hG =>
    obtain ⟨P, hP, hP'⟩ := hG
    refine ⟨_, hP.mul (represents_X φ v), ?_⟩
    simp only [map_mul, hP']
    match v with
    | none => simp [jeval, jval]; rfl
    | some (l, 0) => simp [jeval, jval]; rfl
    | some (l, i + 1) => simp [jeval, jval]; rfl

/-- The hypotheses of the theorems below pass to almost all members of the representing
sequences. -/
theorem eventually_real {J : Type} (D : JetData J) (idx : Fin n → J) {r : ℕ}
    {F : Fin r → MvPolynomial (JVar n) k} {lam0 : MvPolynomial (JVar n) k}
    {lam : Fin n → MvPolynomial (JVar n) k} {mul : Fin r → Fin r → MvPolynomial (JVar n) k}
    (hflow : ∀ a, lam0 * MvPolynomial.pderiv none (F a) + ∑ l, lam l * dtot k l (F a) =
      ∑ b, mul a b * F b) {F' : Fin r → ℕ → MvPolynomial (JVar n) ℝ}
    {lam0' : ℕ → MvPolynomial (JVar n) ℝ} {lam' : Fin n → ℕ → MvPolynomial (JVar n) ℝ}
    {mul' : Fin r → Fin r → ℕ → MvPolynomial (JVar n) ℝ} (hF' : ∀ a, Represents φ (F a) (F' a))
    (hlam0' : Represents φ lam0 lam0') (hlam' : ∀ l, Represents φ (lam l) (lam' l))
    (hmul' : ∀ a b, Represents φ (mul a b) (mul' a b)) {x : ℕ → ℝ} {u : Fin n → ℕ → ℝ}
    (hq : ∀ l, Hyperreal.ofSeq (u l) ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l)))
    (hF : ∀ a, jeval φ D.F idx (.ofSeq x) (fun l => .ofSeq (u l)) (F a) = 0) :
    ∀ᶠ m in hyperfilter ℕ,
      (∀ a, lam0' m * MvPolynomial.pderiv none (F' a m) + ∑ l, lam' l m * dtot ℝ l (F' a m) =
        ∑ b, mul' a b m * F' b m) ∧
      (∀ l, u l m ∈ Ioo (D.a (idx l) : ℝ) (D.b (idx l))) ∧
      ∀ a, jeval (RingHom.id ℝ) D.f idx (x m) (fun l => u l m) (F' a m) = 0 := by
  refine (eventually_all.2 fun a => ?_).and
    ((eventually_all.2 fun l => ?_).and (eventually_all.2 fun a => ?_))
  · have h1 := (hlam0'.mul (hF' a).map_pderiv).add
      (represents_sum Finset.univ fun l => (hlam' l).mul ((hF' a).map_dtot l))
    rw [hflow a] at h1
    exact h1.eventually_eq (represents_sum Finset.univ fun b => (hmul' a b).mul (hF' b))
  · have h1 := hq l
    rw [ratCast_eq_ofSeq, ratCast_eq_ofSeq, mem_Ioo, Hyperreal.ofSeq_lt_ofSeq,
      Hyperreal.ofSeq_lt_ofSeq] at h1
    exact h1.1.and h1.2
  · exact Germ.coe_eq.1 (((hF' a).jeval_eq D idx x u).symm.trans (hF a))

theorem abs_ofSeq_sub_lt {f g d : ℕ → ℝ} :
    |Hyperreal.ofSeq f - Hyperreal.ofSeq g| < Hyperreal.ofSeq d ↔
      ∀ᶠ m in hyperfilter ℕ, |f m - g m| < d m := by
  simp only [abs_lt, eventually_and]
  exact Iff.and (Hyperreal.ofSeq_lt_ofSeq (f := fun m => -d m) (g := fun m => f m - g m))
    (Hyperreal.ofSeq_lt_ofSeq (f := fun m => f m - g m))

end Flow

/-! ### The transfer to the hyperreal numbers -/

variable {k : Type*} [CommRing k] (φ : k →+* ℝ*)

open Flow in
/-- If the vector field does not move the parameter and is not zero at a zero `(X, q)` of the
polynomials `F a`, then there are other zeros over `X` that are arbitrarily close. -/
theorem exists_ne_zero_of_flow {n : ℕ} (idx : Fin n → J) {r : ℕ}
    (F : Fin r → MvPolynomial (JVar n) k) (lam : Fin n → MvPolynomial (JVar n) k)
    (mul : Fin r → Fin r → MvPolynomial (JVar n) k)
    (hflow : ∀ a, ∑ l, lam l * dtot k l (F a) = ∑ b, mul a b * F b) {X : ℝ*} {q : Fin n → ℝ*}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l)))
    (hF : ∀ a, jeval φ D.F idx X q (F a) = 0) (hlam : ∃ l, jeval φ D.F idx X q (lam l) ≠ 0)
    {δ : ℝ*} (hδ : 0 < δ) :
    ∃ q' : Fin n → ℝ*, q' ≠ q ∧ (∀ l, |q' l - q l| < δ) ∧
      ∀ a, jeval φ D.F idx X q' (F a) = 0 := by
  obtain ⟨l₀, hl₀⟩ := hlam
  obtain ⟨x, rfl⟩ := Hyperreal.ofSeq_surjective X
  obtain ⟨d, rfl⟩ := Hyperreal.ofSeq_surjective δ
  choose u hu using fun l => Hyperreal.ofSeq_surjective (q l)
  obtain rfl := funext hu
  choose F' hF' using fun a => exists_represents φ (F a)
  choose lam' hlam' using fun l => exists_represents φ (lam l)
  choose mul' hmul' using fun a b => exists_represents φ (mul a b)
  rw [(hlam' l₀).jeval_eq D idx x u] at hl₀
  have h1 : ∀ᶠ m in hyperfilter ℕ, ∃ q' : Fin n → ℝ, q' l₀ ≠ u l₀ m ∧
      (∀ l, |q' l - u l m| < d m) ∧
      ∀ a, jeval (RingHom.id ℝ) D.f idx (x m) q' (F' a m) = 0 := by
    filter_upwards [eventually_real D idx (by simpa using hflow) hF' represents_zero hlam' hmul' hq
      hF, Ultrafilter.eventually_not.2 fun h => hl₀ (Germ.coe_eq.2 h),
      Hyperreal.ofSeq_lt_ofSeq.1 hδ] with m h1 h2 h3
    exact exists_ne_zero_real D idx _ (fun l => lam' l m) (fun a b => mul' a b m)
      (by simpa using h1.1) h1.2.1 h1.2.2 h2 h3
  obtain ⟨q', hq'⟩ := h1.choice
  refine ⟨fun l => .ofSeq fun m => q' m l, fun h => ?_, fun l => ?_, fun a => ?_⟩
  · obtain ⟨m, hm, hm'⟩ := (hq'.and (Germ.coe_eq.1 (congrFun h l₀))).exists
    exact hm.1 hm'
  · exact abs_ofSeq_sub_lt.2 (hq'.mono fun m hm => hm.2.1 l)
  · rw [(hF' a).jeval_eq D idx x]
    exact Germ.coe_eq.2 (hq'.mono fun m hm => hm.2.2 a)

open Flow in
/-- If the vector field moves the parameter at a zero `(X, q)` of the polynomials `F a`, then there
are zeros near `q` over all `X'` near `X`. -/
theorem exists_zero_of_flow {n : ℕ} (idx : Fin n → J) {r : ℕ}
    (F : Fin r → MvPolynomial (JVar n) k) (lam0 : MvPolynomial (JVar n) k)
    (lam : Fin n → MvPolynomial (JVar n) k) (mul : Fin r → Fin r → MvPolynomial (JVar n) k)
    (hflow : ∀ a, lam0 * MvPolynomial.pderiv none (F a) + ∑ l, lam l * dtot k l (F a) =
      ∑ b, mul a b * F b) {X : ℝ*} {q : Fin n → ℝ*}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l)))
    (hF : ∀ a, jeval φ D.F idx X q (F a) = 0) (hlam : jeval φ D.F idx X q lam0 ≠ 0)
    {δ : ℝ*} (hδ : 0 < δ) :
    ∃ η > 0, ∀ X' : ℝ*, |X' - X| < η → ∃ q' : Fin n → ℝ*, (∀ l, |q' l - q l| < δ) ∧
      ∀ a, jeval φ D.F idx X' q' (F a) = 0 := by
  obtain ⟨x, rfl⟩ := Hyperreal.ofSeq_surjective X
  obtain ⟨d, rfl⟩ := Hyperreal.ofSeq_surjective δ
  choose u hu using fun l => Hyperreal.ofSeq_surjective (q l)
  obtain rfl := funext hu
  choose F' hF' using fun a => exists_represents φ (F a)
  obtain ⟨lam0', hlam0'⟩ := exists_represents φ lam0
  choose lam' hlam' using fun l => exists_represents φ (lam l)
  choose mul' hmul' using fun a b => exists_represents φ (mul a b)
  rw [hlam0'.jeval_eq D idx x u] at hlam
  have h1 : ∀ᶠ m in hyperfilter ℕ, ∃ η > 0, ∀ X' : ℝ, |X' - x m| < η → ∃ q' : Fin n → ℝ,
      (∀ l, |q' l - u l m| < d m) ∧
      ∀ a, jeval (RingHom.id ℝ) D.f idx X' q' (F' a m) = 0 := by
    filter_upwards [eventually_real D idx hflow hF' hlam0' hlam' hmul' hq hF,
      Ultrafilter.eventually_not.2 fun h => hlam (Germ.coe_eq.2 h), Hyperreal.ofSeq_lt_ofSeq.1 hδ]
      with m h1 h2 h3
    exact exists_zero_real D idx _ (lam0' m) (fun l => lam' l m) (fun a b => mul' a b m)
      h1.1 h1.2.1 h1.2.2 h2 h3
  obtain ⟨η, hη⟩ := h1.choice
  refine ⟨.ofSeq η, Hyperreal.ofSeq_lt_ofSeq.2 (hη.mono fun m hm => hm.1), fun X' hX' => ?_⟩
  obtain ⟨x', rfl⟩ := Hyperreal.ofSeq_surjective X'
  obtain ⟨q', hq'⟩ := (hη.mp ((abs_ofSeq_sub_lt.1 hX').mono fun m h2 h3 => h3.2 _ h2)).choice
  refine ⟨fun l => .ofSeq fun m => q' m l, fun l => ?_, fun a => ?_⟩
  · exact abs_ofSeq_sub_lt.2 (hq'.mono fun m hm => hm.1 l)
  · rw [(hF' a).jeval_eq D idx x']
    exact Germ.coe_eq.2 (hq'.mono fun m hm => hm.2 a)

end GenericJets
