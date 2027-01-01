module

public import Formalized.Common.ODim
public import Formalized.Common.RealFieldWith
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Formalized.P0066.Poly.Functions
import Formalized.P0066.Poly.Homomorphisms

/-!
# A definable torsion-free group that does not split, in a polynomially bounded structure

There is a function `F : ℝ × ℝ → ℝ` such that the structure `(ℝ, ≤, +, ·, F)` is o-minimal and
polynomially bounded and has the following property. The set `G = (0, ∞) × ℝ` with the operation

    (x, s) * (y, t) = (x * y, s + t + F x y)

is an abelian torsion-free group, and `{1} × ℝ` is the only definable subgroup of `G` of dimension
one (`P0066.Poly.exists_polynomiallyBounded`).

## The proof

Let `g` be a function as in `P0066.Poly.exists_pair`, and let `g' s = g s - s * log s`. We put
`B x = x * g (1 / x) - g 1` for `x ≥ 1` and `B x = -B (1 / x)` for `0 < x < 1`, and we define `B'`
in the same way with `g'`. Then `B' x = B x + log x`. So both functions give the same function
`F x y = B (x * y) - B x - B y`. Since `F` is definable in the structure `(ℝ, ≤, +, ·, g)`, the
structure `M = (ℝ, ≤, +, ·, F)` is o-minimal and polynomially bounded.

The map `(x, s) ↦ (x, s - B x)` is an isomorphism of `G` and the direct product of the
multiplicative group of positive real numbers and the additive group of real numbers. It is
definable in `(ℝ, ≤, +, ·, g)`. In this polynomially bounded structure the product has only two
definable subgroups of dimension one, `{1} × ℝ` and `(0, ∞) × {0}` (`P0066.Poly.subgroup_cases`),
because there is no definable homomorphism other than zero between the factors. So a definable
subgroup of `G` of dimension one is `{1} × ℝ` or the graph of `B`. For the same reason, with the
structure `(ℝ, ≤, +, ·, g')`, it is `{1} × ℝ` or the graph of `B'`. Hence it is `{1} × ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v

namespace P0066.Poly

/-! ### Subgroups of the direct product -/

/-- In a polynomially bounded o-minimal structure the product of the multiplicative group of
positive real numbers and the additive group of real numbers has only four definable subgroups. -/
theorem subgroup_cases {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ] [L.OrderedStructure ℝ]
    [L.DefinableField ℝ] [L.IsOMinimal ℝ] (hL : L.IsPolynomiallyBounded) {K : Set (ℝ × ℝ)}
    (hK : L.DefinableOver (univ : Set ℝ) fun p : ℝ × ℝ => p ∈ K) (hpos : ∀ p ∈ K, 0 < p.1)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K)
    (hmul : ∀ x u y v, (x, u) ∈ K → (y, v) ∈ K → (x * y, u + v) ∈ K)
    (hinv : ∀ x u, (x, u) ∈ K → (x⁻¹, -u) ∈ K) :
    K = {((1 : ℝ), (0 : ℝ))} ∨ K = {p | p.1 = 1} ∨ K = {p | 0 < p.1 ∧ p.2 = 0} ∨
      K = {p | 0 < p.1} := by
  have hK' {X : Type} [PlotSpace L ℝ X] {f g : X → ℝ} (hf : L.DefinableOver (univ : Set ℝ) f)
      (hg : L.DefinableOver (univ : Set ℝ) g) :
      L.DefinableOver (univ : Set ℝ) fun x => (f x, g x) ∈ K := hK.comp (hf.prodMk hg)
  let A : AddSubgroup ℝ :=
    { carrier := {u | ((1 : ℝ), u) ∈ K}
      add_mem' := fun {u v} hu hv => by simpa using hmul 1 u 1 v hu hv
      zero_mem' := h1
      neg_mem' := fun {u} hu => by simpa using hinv 1 u hu }
  have hA := addSubgroup_eq_bot_or_eq_top (L := L) A
    (hK' (DefinableOver.const ((L.dcl ℝ).le_closure _ (mem_univ _))) .id)
  have hP := eq_singleton_or_eq_Ioi (L := L) (P := {x | ∃ u, (x, u) ∈ K})
    (.exists_elem (hK' .fst .snd)) (fun x ⟨u, hu⟩ => hpos _ hu) ⟨0, h1⟩
    (fun x ⟨u, hu⟩ y ⟨v, hv⟩ => ⟨_, hmul x u y v hu hv⟩) fun x ⟨u, hu⟩ => ⟨_, hinv x u hu⟩
  have hsub {x u v : ℝ} (hu : (x, u) ∈ K) (hv : (x, v) ∈ K) : u - v ∈ A := by
    have h2 := hmul _ _ _ _ hu (hinv _ _ hv)
    rwa [mul_inv_cancel₀ (hpos _ hu).ne', ← sub_eq_add_neg] at h2
  have hPiff (x : ℝ) : (∃ u, (x, u) ∈ K) ↔ x ∈ {x | ∃ u, (x, u) ∈ K} := Iff.rfl
  rcases hA with hA | hA
  · -- the fibres have at most one element
    have huniq {x u v : ℝ} (hu : (x, u) ∈ K) (hv : (x, v) ∈ K) : u = v := by
      have h2 := hsub hu hv
      rwa [hA, AddSubgroup.mem_bot, sub_eq_zero] at h2
    rcases hP with hP | hP
    · refine .inl (eq_singleton_iff_unique_mem.2 ⟨h1, fun ⟨x, u⟩ hu => ?_⟩)
      have hx : x = 1 := hP.subset ⟨u, hu⟩
      subst hx
      rw [huniq hu h1]
    · refine .inr (.inr (.inl ?_))
      have h2 (x : ℝ) : ∃ u, (0 < x → (x, u) ∈ K) ∧ (¬ 0 < x → u = 0) := by
        by_cases hx : 0 < x
        · obtain ⟨u, hu⟩ := hP.superset hx
          exact ⟨u, fun _ => hu, fun h => absurd hx h⟩
        · exact ⟨0, fun h => absurd h hx, fun _ => rfl⟩
      choose h hh hh0 using h2
      have hhd : L.DefinableOver (univ : Set ℝ) h := by
        refine .of_graph ?_
        have h3 : (fun p : ℝ × ℝ => h p.1 = p.2) =
            fun p => (0 < p.1 ∧ (p.1, p.2) ∈ K) ∨ (¬ 0 < p.1 ∧ p.2 = 0) := by
          funext p
          by_cases hp : 0 < p.1
          · simp only [hp, true_and, not_true_eq_false, false_and, or_false]
            exact propext ⟨fun h4 => h4 ▸ hh _ hp, fun h4 => huniq (hh _ hp) h4⟩
          · simp only [hp, false_and, not_false_eq_true, true_and, false_or, hh0 _ hp]
            exact propext eq_comm
        rw [h3]
        have h4 := hK' (X := ℝ × ℝ) .fst .snd
        fun_prop
      have h0 {x : ℝ} (hx : 0 < x) : h x = 0 := eq_zero_of_map_mul hL hhd (fun x y hx hy =>
        huniq (hh _ (mul_pos hx hy)) (hmul _ _ _ _ (hh _ hx) (hh _ hy))) hx
      ext ⟨x, u⟩
      constructor
      · intro hu
        have hx : 0 < x := hpos _ hu
        exact ⟨hx, (huniq hu (hh x hx)).trans (h0 hx)⟩
      · rintro ⟨hx, hu⟩
        have hx : 0 < x := hx
        have h3 := hh x hx
        rwa [h0 hx, ← show u = 0 from hu] at h3
  · -- the fibres are lines
    have hall {x u : ℝ} (hu : (x, u) ∈ K) (v : ℝ) : (x, v) ∈ K := by
      have h2 : ((1 : ℝ), v - u) ∈ K := (hA ▸ AddSubgroup.mem_top _ : v - u ∈ A)
      simpa using hmul _ _ _ _ hu h2
    rcases hP with hP | hP
    · refine .inr (.inl (Set.ext fun ⟨x, u⟩ => ⟨fun hu => hP.subset ⟨u, hu⟩, fun hx => ?_⟩))
      have hx : x = 1 := hx
      exact hx ▸ hall h1 u
    · refine .inr (.inr (.inr (Set.ext fun ⟨x, u⟩ => ⟨fun hu => hpos _ hu, fun hx => ?_⟩)))
      obtain ⟨v, hv⟩ := hP.superset hx
      exact hall hv u

/-! ### The function `F` -/

/-- The function `B x = x * g (1 / x) - g 1` for `x ≥ 1`, and `B x = -B (1 / x)` for
`0 < x < 1`. -/
noncomputable def primitive (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 1 ≤ x then x * g x⁻¹ - g 1 else -(x⁻¹ * g x - g 1)

/-- The function `F x y = B (x * y) - B x - B y` for positive `x` and `y`. -/
noncomputable def cocycle (B : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then B (x * y) - B x - B y else 0

/-- If one subtracts `s * log s` from `g`, then the logarithm is added to `B`. -/
theorem primitive_eq_add_log {g g' : ℝ → ℝ} (h : ∀ s ∈ Ioc (0 : ℝ) 1, g' s = g s - s * Real.log s)
    {x : ℝ} (hx : 0 < x) : primitive g' x = primitive g x + Real.log x := by
  have h1 : g' 1 = g 1 := by simpa using h 1 ⟨one_pos, le_rfl⟩
  by_cases hx1 : 1 ≤ x
  · simp only [primitive, hx1, ↓reduceIte, h1, h x⁻¹ ⟨inv_pos.2 hx, inv_le_one_of_one_le₀ hx1⟩,
      Real.log_inv]
    field_simp
    ring
  · simp only [primitive, hx1, ↓reduceIte, h1, h x ⟨hx, (not_le.1 hx1).le⟩]
    field_simp
    ring

theorem cocycle_congr {B B' : ℝ → ℝ} (h : ∀ x, 0 < x → B' x = B x + Real.log x) :
    cocycle B' = cocycle B := by
  funext x y
  by_cases hxy : 0 < x ∧ 0 < y
  · simp only [cocycle, hxy, and_self, ↓reduceIte, h _ hxy.1, h _ hxy.2, h _ (mul_pos hxy.1 hxy.2),
      Real.log_mul hxy.1.ne' hxy.2.ne']
    ring
  · simp only [cocycle, hxy, ↓reduceIte]

section Definable

variable {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ] [L.OrderedStructure ℝ]
  [L.DefinableField ℝ] {A : Set ℝ}

theorem definableOver_primitive {g : ℝ → ℝ} (hg : L.DefinableOver A g) :
    L.DefinableOver A (primitive g) := by
  unfold primitive
  fun_prop

theorem definableOver_cocycle {B : ℝ → ℝ} (hB : L.DefinableOver A B) :
    L.DefinableOver A fun v : Fin 2 → ℝ => cocycle B (v 0) (v 1) := by
  have h := DefinableOver.ite (L := L) (A := A) (P := fun v : Fin 2 → ℝ => 0 < v 0 ∧ 0 < v 1)
    (f := fun v => B (v 0 * v 1) - B (v 0) - B (v 1)) (g := fun _ => 0) (by fun_prop)
    (by fun_prop) (by fun_prop)
  convert h using 2 with v
  unfold cocycle
  congr

end Definable

/-! ### The group -/

/-- The set `(0, ∞) × ℝ`. -/
abbrev HalfPlane : Type := {v : Fin 2 → ℝ // 0 < v 0}

/-- The bijection `(x, s) ↦ (x, s - B x)` onto the direct product of the two groups. -/
noncomputable def toProd (B : ℝ → ℝ) : HalfPlane ≃ {x : ℝ // 0 < x} × Multiplicative ℝ where
  toFun v := (⟨v.1 0, v.2⟩, .ofAdd (v.1 1 - B (v.1 0)))
  invFun p := ⟨![p.1, p.2.toAdd + B p.1], p.1.2⟩
  left_inv v := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp
  right_inv p := by simp

/-- The operation `(x, s) * (y, t) = (x * y, s + t + F x y)` gives an abelian torsion-free
group. -/
theorem exists_commGroup (B : ℝ → ℝ) : ∃ _ : CommGroup HalfPlane,
    (∀ g h : HalfPlane, (g * h).1 =
      ![g.1 0 * h.1 0, g.1 1 + h.1 1 + cocycle B (g.1 0) (h.1 0)]) ∧
    ∀ g : HalfPlane, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1 := by
  let _ : CommGroup HalfPlane := (toProd B).commGroup
  have hmul (g h : HalfPlane) : toProd B (g * h) = toProd B g * toProd B h :=
    (toProd B).apply_symm_apply _
  have hone : toProd B 1 = 1 := (toProd B).apply_symm_apply _
  refine ⟨(toProd B).commGroup, fun g h => ?_, fun g k hk hg => ?_⟩
  · have h1 : g * h = (toProd B).symm (toProd B g * toProd B h) := rfl
    rw [h1]
    have h2 : cocycle B (g.1 0) (h.1 0) = B (g.1 0 * h.1 0) - B (g.1 0) - B (h.1 0) :=
      ite_eq_left ⟨g.2, h.2⟩
    refine funext fun i => ?_
    fin_cases i
    · simp [toProd]
    · simp [toProd, h2]
      ring
  · have hpow (k : ℕ) : toProd B (g ^ k) = toProd B g ^ k := by
      induction k with
      | zero => rw [pow_zero, pow_zero, hone]
      | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
    have h1 := hpow k
    rw [hg, hone] at h1
    refine (toProd B).injective (hone ▸ Prod.ext (Subtype.ext ?_) ?_)
    · have h2 : (1 : ℝ) = (toProd B g).1.1 ^ k := by
        simpa using congrArg (fun p => (p.1 : ℝ)) h1
      exact (pow_eq_one_iff_of_nonneg (toProd B g).1.2.le hk).1 h2.symm
    · have h2 := congrArg (fun p => p.2.toAdd) h1
      refine Multiplicative.toAdd.injective ?_
      simpa [hk] using h2.symm

/-! ### The definable subgroups -/

section Subgroups

variable {B : ℝ → ℝ} {_ : CommGroup HalfPlane} (hG : ∀ g h : HalfPlane, (g * h).1 =
  ![g.1 0 * h.1 0, g.1 1 + h.1 1 + cocycle B (g.1 0) (h.1 0)])

/-- The isomorphism onto the direct product. -/
noncomputable def mulEquiv : HalfPlane ≃* {x : ℝ // 0 < x} × Multiplicative ℝ :=
  .mk' (toProd B) fun g h => by
    have h2 : cocycle B (g.1 0) (h.1 0) = B (g.1 0 * h.1 0) - B (g.1 0) - B (h.1 0) :=
      ite_eq_left ⟨g.2, h.2⟩
    refine Prod.ext (Subtype.ext ?_) (Multiplicative.toAdd.injective ?_)
    · change (g * h).1 0 = g.1 0 * h.1 0
      rw [hG]
      rfl
    · change (g * h).1 1 - B ((g * h).1 0) = g.1 1 - B (g.1 0) + (h.1 1 - B (h.1 0))
      rw [hG]
      change g.1 1 + h.1 1 + cocycle B (g.1 0) (h.1 0) - B (g.1 0 * h.1 0) = _
      rw [h2]
      ring

/-- The image of a subgroup in the direct product, as a set of pairs of real numbers. -/
def imageSet (B : ℝ → ℝ) (H : Subgroup HalfPlane) : Set (ℝ × ℝ) :=
  {p | ![p.1, p.2 + B p.1] ∈ Subtype.val '' (H : Set HalfPlane)}

include hG in
theorem mem_imageSet (H : Subgroup HalfPlane) (a : {x : ℝ // 0 < x} × Multiplicative ℝ) :
    ((a.1 : ℝ), a.2.toAdd) ∈ imageSet B H ↔ (mulEquiv hG).symm a ∈ H := by
  constructor
  · rintro ⟨g, hg, h⟩
    rwa [← show g = (mulEquiv hG).symm a from Subtype.ext h]
  · exact fun h => ⟨_, h, rfl⟩

/-- The image of the subgroup is trivial, or `{1} × ℝ`, or `(0, ∞) × {0}`, or the whole group. -/
def HasFourCases (B : ℝ → ℝ) (H : Subgroup HalfPlane) : Prop :=
  imageSet B H = {((1 : ℝ), (0 : ℝ))} ∨ imageSet B H = {p | p.1 = 1} ∨
    imageSet B H = {p | 0 < p.1 ∧ p.2 = 0} ∨ imageSet B H = {p | 0 < p.1}

include hG in
theorem hasFourCases_of_definable {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ]
    [L.OrderedStructure ℝ] [L.DefinableField ℝ] [L.IsOMinimal ℝ] (hL : L.IsPolynomiallyBounded)
    (hB : L.DefinableOver (univ : Set ℝ) B) (H : Subgroup HalfPlane)
    (hH : (univ : Set ℝ).Definable L (Subtype.val '' (H : Set HalfPlane))) :
    HasFourCases B H := by
  have hpos : ∀ p ∈ imageSet B H, 0 < p.1 := by
    rintro p ⟨g, -, hg⟩
    have h1 := g.2
    rwa [hg] at h1
  refine subgroup_cases hL ?_ hpos ?_ (fun x u y v hu hv => ?_) fun x u hu => ?_
  · refine (isDefinableSetOver_iff_definable.2 hH).comp
      (g := fun p : ℝ × ℝ => ![p.1, p.2 + B p.1]) ?_
    fun_prop
  · exact (mem_imageSet hG H 1).2 (by rw [map_one]; exact H.one_mem)
  · have h1 := H.mul_mem ((mem_imageSet hG H (⟨x, hpos _ hu⟩, .ofAdd u)).1 hu)
      ((mem_imageSet hG H (⟨y, hpos _ hv⟩, .ofAdd v)).1 hv)
    rw [← map_mul] at h1
    exact (mem_imageSet hG H _).2 h1
  · have h1 := H.inv_mem ((mem_imageSet hG H (⟨x, hpos _ hu⟩, .ofAdd u)).1 hu)
    rw [← map_inv] at h1
    exact (mem_imageSet hG H _).2 h1

theorem mem_iff_mem_imageSet (B : ℝ → ℝ) (H : Subgroup HalfPlane) (g : HalfPlane) :
    g ∈ H ↔ (g.1 0, g.1 1 - B (g.1 0)) ∈ imageSet B H := by
  have h1 : ![g.1 0, g.1 1 - B (g.1 0) + B (g.1 0)] = g.1 := by
    refine funext fun i => ?_
    fin_cases i <;> simp
  rw [imageSet, mem_ofPred_eq, h1]
  exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨g', h, h2⟩ => Subtype.ext h2 ▸ h⟩

omit hG in
/-- If a subgroup has the four cases for `B` and for `B'`, where `B' x = B x + log x`, then it is
finite, or `{1} × ℝ`, or the whole group. -/
theorem cases_of_add_log {B' : ℝ → ℝ} (hBB' : ∀ x, 0 < x → B' x = B x + Real.log x)
    {H : Subgroup HalfPlane} (hH : HasFourCases B H) (hH' : HasFourCases B' H) :
    (Subtype.val '' (H : Set HalfPlane)).Finite ∨ (∀ g, g ∈ H ↔ g.1 0 = 1) ∨ ∀ g, g ∈ H := by
  rcases hH with h | h | h | h
  · -- the trivial subgroup
    left
    refine (finite_singleton (![1, B 1] : Fin 2 → ℝ)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    have h1 := (mem_iff_mem_imageSet B H g).1 hg
    rw [h, mem_singleton_iff, Prod.mk.injEq] at h1
    refine funext fun i => ?_
    fin_cases i
    · simpa using h1.1
    · have h2 := h1.2
      rw [h1.1, sub_eq_zero] at h2
      simpa using h2
  · exact .inr (.inl fun g => by rw [mem_iff_mem_imageSet B H g, h]; rfl)
  · -- the graph of `B` is not one of the four subgroups for `B'`
    exfalso
    have h1 (x u : ℝ) (hx : 0 < x) : (x, u) ∈ imageSet B' H ↔ u + Real.log x = 0 := by
      have h2 : (x, u) ∈ imageSet B' H ↔ (x, u + Real.log x) ∈ imageSet B H := by
        simp only [imageSet, mem_ofPred_eq, hBB' x hx]
        rw [show u + (B x + Real.log x) = u + Real.log x + B x by ring]
      rw [h2, h]
      exact and_iff_right hx
    have he := Real.exp_pos 1
    have h2 : (Real.exp 1, (-1 : ℝ)) ∈ imageSet B' H := (h1 _ _ he).2 (by simp)
    have h3 : ((1 : ℝ), (1 : ℝ)) ∉ imageSet B' H := fun h3 => by
      have h4 := (h1 _ _ one_pos).1 h3
      simp at h4
    have he1 : Real.exp 1 ≠ 1 := by simp
    rcases hH' with h' | h' | h' | h'
    · rw [h', mem_singleton_iff, Prod.mk.injEq] at h2
      exact he1 h2.1
    · rw [h'] at h2
      exact he1 h2
    · rw [h'] at h2
      have h4 : (-1 : ℝ) = 0 := h2.2
      norm_num at h4
    · rw [h'] at h3
      exact h3 (show (0 : ℝ) < 1 from one_pos)
  · exact .inr (.inr fun g => by rw [mem_iff_mem_imageSet B H g, h]; exact g.2)

end Subgroups

/-! ### Dimensions -/

/-- The line `{1} × ℝ` has dimension one. -/
theorem oDim_line : oDim {w : Fin 2 → ℝ | w 0 = 1} = 1 := by
  refine le_antisymm (oDim_le_of_forall fun d σ hσ h => ?_) (le_oDim (fun _ => 1)
    (Function.injective_of_subsingleton _) ?_)
  · by_contra hd
    have h1 : d = 2 := by
      have h2 := Fintype.card_le_of_injective σ hσ
      simp only [Fintype.card_fin] at h2
      omega
    subst h1
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hσ 0
    obtain ⟨y, hy⟩ := h
    -- one coordinate is constant on the image
    have h2 : (fun x : Fin 2 → ℝ => x ∘ σ) '' {w : Fin 2 → ℝ | w 0 = 1} ⊆ {y | y j = 1} := by
      rintro _ ⟨x, hx, rfl⟩
      change x (σ j) = 1
      rw [hj]
      exact hx
    have h3 : Function.update y j (y j) ∈ interior {y : Fin 2 → ℝ | y j = 1} := by
      rw [Function.update_eq_self]
      exact interior_mono h2 hy
    have h4 : ∀ᶠ t in nhds (y j), Function.update y j t ∈ {y : Fin 2 → ℝ | y j = 1} :=
      (continuous_const.update j continuous_id).continuousAt.eventually_mem
        (mem_interior_iff_mem_nhds.1 h3)
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
    have h6 : Function.update y j (y j + ε / 2) j = 1 := h5 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have h7 : Function.update y j (y j) j = 1 := h4.self_of_nhds
    rw [Function.update_self] at h6 h7
    linarith
  · rw [show (fun x : Fin 2 → ℝ => x ∘ fun _ : Fin 1 => (1 : Fin 2)) '' {w | w 0 = 1} = univ from
      eq_univ_of_forall fun y => ⟨![1, y 0], rfl, funext fun i => by
        rw [Subsingleton.elim i 0]; rfl⟩, interior_univ]
    exact univ_nonempty

/-! ### The theorem -/

section Reduct

variable {g : ℝ → ℝ}
  (hg : letI := realFieldWith fun v : Fin 1 → ℝ => g (v 0);
    (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded)

include hg in
/-- The function `F` is definable in the structure `(ℝ, ≤, +, ·, g)`. So the structure
`(ℝ, ≤, +, ·, F)` is o-minimal and polynomially bounded, and its definable subgroups have the four
cases for `B`. -/
theorem reduct : letI := realFieldWith fun v : Fin 2 → ℝ => cocycle (primitive g) (v 0) (v 1);
    (realFieldLang 2).IsOMinimal ℝ ∧ (realFieldLang 2).IsPolynomiallyBounded ∧
      ∀ _ : CommGroup HalfPlane, (∀ g₁ g₂ : HalfPlane, (g₁ * g₂).1 =
        ![g₁.1 0 * g₂.1 0, g₁.1 1 + g₂.1 1 + cocycle (primitive g) (g₁.1 0) (g₂.1 0)]) →
        ∀ H : Subgroup HalfPlane,
          (univ : Set ℝ).Definable (realFieldLang 2) (Subtype.val '' (H : Set HalfPlane)) →
            HasFourCases (primitive g) H := by
  let := realFieldWith fun v : Fin 1 → ℝ => g (v 0)
  have := orderedStructure_realFieldWith fun v : Fin 1 → ℝ => g (v 0)
  have := definableField_realFieldWith fun v : Fin 1 → ℝ => g (v 0)
  obtain ⟨h1, h2⟩ := hg
  have h3 : (realFieldLang 1).DefinableOver (univ : Set ℝ) g :=
    ((definableOver_realFieldWith fun v : Fin 1 → ℝ => g (v 0)).mono (empty_subset _)).comp
      (g := fun x : ℝ => fun _ : Fin 1 => x) (by fun_prop)
  have h4 := definableOver_primitive h3
  have h5 := definableOver_cocycle h4
  exact ⟨isOMinimal_realFieldWith h5, isPolynomiallyBounded_realFieldWith h2 h5,
    fun _ hG H hH => hasFourCases_of_definable hG h2 h4 H (definable_of_realFieldWith h5 hH)⟩

end Reduct

/-- **Theorem 1.2.** There is a function `F : ℝ × ℝ → ℝ` such that the structure
`(ℝ, ≤, +, ·, F)` is o-minimal and polynomially bounded and has the following property. The set
`(0, ∞) × ℝ` with the operation `(x, s) * (y, t) = (x * y, s + t + F x y)` is an abelian
torsion-free group, and `{1} × ℝ` is the only subgroup of dimension one that is definable with
parameters. -/
theorem exists_polynomiallyBounded :
    ∃ F : ℝ → ℝ → ℝ, letI := realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1);
      (realFieldLang 2).IsOMinimal ℝ ∧ (realFieldLang 2).IsPolynomiallyBounded ∧
      ∃ _ : CommGroup HalfPlane,
        (∀ g h : HalfPlane, (g * h).1 =
          ![g.1 0 * h.1 0, g.1 1 + h.1 1 + F (g.1 0) (h.1 0)]) ∧
        (∀ g : HalfPlane, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) ∧
        ∀ H : Subgroup HalfPlane,
          ((univ : Set ℝ).Definable (realFieldLang 2) (Subtype.val '' (H : Set HalfPlane)) ∧
            oDim (Subtype.val '' (H : Set HalfPlane)) = 1) ↔ ∀ g, g ∈ H ↔ g.1 0 = 1 := by
  obtain ⟨g, hg, hg'⟩ := exists_pair
  have hBB' (x : ℝ) (hx : 0 < x) := primitive_eq_add_log (x := x)
    (g := (Icc (0 : ℝ) 1).indicator g)
    (g' := (Icc (0 : ℝ) 1).indicator fun s => g s - s * Real.log s) (fun s hs => by
      rw [indicator_of_mem (Ioc_subset_Icc_self hs), indicator_of_mem (Ioc_subset_Icc_self hs)]) hx
  obtain ⟨hO, hP, hcases⟩ := reduct hg
  have hcases' := reduct hg'
  rw [cocycle_congr hBB'] at hcases'
  refine ⟨cocycle (primitive ((Icc (0 : ℝ) 1).indicator g)), hO, hP, ?_⟩
  obtain ⟨G, hG, htf⟩ := exists_commGroup (primitive ((Icc (0 : ℝ) 1).indicator g))
  refine ⟨G, hG, htf, fun H => ⟨fun ⟨hH, hd⟩ => ?_, fun h => ?_⟩⟩
  · rcases cases_of_add_log hBB' (hcases G hG H hH) (hcases'.2.2 G hG H hH) with h | h | h
    · rw [oDim_eq_zero_of_finite h] at hd
      exact absurd hd zero_ne_one
    · exact h
    · have h1 : {w : Fin 2 → ℝ | 0 < w 0} ⊆ Subtype.val '' (H : Set HalfPlane) :=
        fun w hw => ⟨⟨w, hw⟩, h _, rfl⟩
      have h2 : IsOpen {w : Fin 2 → ℝ | 0 < w 0} := isOpen_lt continuous_const (continuous_apply 0)
      rw [oDim_eq_of_interior_nonempty
        ⟨![1, 0], interior_mono h1 (h2.interior_eq.symm ▸ (one_pos : (0 : ℝ) < 1))⟩] at hd
      norm_num at hd
  · have h1 : Subtype.val '' (H : Set HalfPlane) = {w : Fin 2 → ℝ | w 0 = 1} := by
      ext w
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (h g).1 hg
      · intro hw
        have hw1 : w 0 = 1 := hw
        exact ⟨⟨w, hw1 ▸ one_pos⟩, (h _).2 hw1, rfl⟩
    rw [h1]
    refine ⟨?_, oDim_line⟩
    let := realFieldWith fun v : Fin 2 → ℝ =>
      cocycle (primitive ((Icc (0 : ℝ) 1).indicator g)) (v 0) (v 1)
    have := orderedStructure_realFieldWith fun v : Fin 2 → ℝ =>
      cocycle (primitive ((Icc (0 : ℝ) 1).indicator g)) (v 0) (v 1)
    have := definableField_realFieldWith fun v : Fin 2 → ℝ =>
      cocycle (primitive ((Icc (0 : ℝ) 1).indicator g)) (v 0) (v 1)
    exact definableOver_iff_definable.1 (by fun_prop :
      (realFieldLang 2).DefinableOver (univ : Set ℝ) fun w : Fin 2 → ℝ => w 0 = 1)

end P0066.Poly
