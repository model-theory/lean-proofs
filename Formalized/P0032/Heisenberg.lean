module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.Tactic.Group

/-!
# P0032: products of Heisenberg groups

This file corresponds to Section 4 of the paper. There `Γᵢ` is a Heisenberg group with the
generators `p_s`, `q_s` for all sequences `s` of length `i` with entries `0` and `1`, and with a
central element `zᵢ`. The product of the groups `Γ₀, …, Γₙ₋₁` is `Dₙ`, and the product of all of
them is `D`. We do not need the groups themselves, but only elements that satisfy the relations of
the generators.

* `P0032.Gen i`: the generators of `Γᵢ`.
* `P0032.IsHeisenberg f`: the elements `f i g` of a group satisfy the relations (4.2) of the paper,
  the elements for `zᵢ` commute with all others, and the elements for different `i` commute. The
  images of the generators under a homomorphism from `D` have these properties. In the group `Γᵢ`
  the elements `p_s` also commute with each other, and so do the `q_s`, but we do not need this.
* `P0032.centre f n`: the image of the element `Zₙ = z₀ z₁ ⋯ zₙ₋₁`.
* `P0032.IsHeisenberg.prod_p_mul_prod_q`: the commutator of the products that belong to two infinite
  sequences `σ` and `τ`.
* `P0032.smul_eq_of_commutator`: Lemma 4.1 of the paper, without the group `D`.
* `P0032.Index`: a linear order with automorphisms `p s`, `q s` and `z` that satisfy the relations
  of `Γᵢ`, and `x < z x`. It replaces the invariant order of the group `Γᵢ`.
-/

@[expose] public section

open Cardinal

namespace P0032

/-! ### The generators and their relations -/

/-- The generators `p_s`, `q_s` and `zᵢ` of the group `Γᵢ` of the paper. -/
inductive Gen (i : ℕ) : Type
  | p (s : Fin i → Bool)
  | q (s : Fin i → Bool)
  | z
  deriving DecidableEq

/-- The generators of the group `Γᵢ` are the elements of a finite type. -/
def Gen.equiv (i : ℕ) : Gen i ≃ Option (Bool × (Fin i → Bool)) where
  toFun
    | .p s => some (true, s)
    | .q s => some (false, s)
    | .z => none
  invFun
    | some (true, s) => .p s
    | some (false, s) => .q s
    | none => .z
  left_inv := by rintro (s | s | _) <;> rfl
  right_inv := by rintro (_ | ⟨_ | _, s⟩) <;> rfl

instance (i : ℕ) : Finite (Gen i) := .of_equiv _ (Gen.equiv i).symm

variable {G : Type*} [Group G]

/-- The elements `f i g` of the group `G` satisfy the relations that we need for the generators of
the product of the groups `Γᵢ`. -/
structure IsHeisenberg (f : ∀ i, Gen i → G) : Prop where
  p_mul_q (i : ℕ) (s : Fin i → Bool) : f i (.p s) * f i (.q s) = f i (.q s) * f i (.p s) * f i .z
  commute_p_q (i : ℕ) {s t : Fin i → Bool} : s ≠ t → Commute (f i (.p s)) (f i (.q t))
  commute_z (i : ℕ) (g : Gen i) : Commute (f i .z) (f i g)
  commute {i j : ℕ} (hij : i ≠ j) (g : Gen i) (h : Gen j) : Commute (f i g) (f j h)

namespace IsHeisenberg

variable {H : Type*} [Group H] {f : ∀ i, Gen i → G}

/-- The images under a homomorphism satisfy the relations. -/
theorem map (h : IsHeisenberg f) (φ : G →* H) : IsHeisenberg fun i g ↦ φ (f i g) where
  p_mul_q i s := by simp only [← map_mul, h.p_mul_q]
  commute_p_q i _ _ hst := Commute.map (h.commute_p_q i hst) φ
  commute_z i g := Commute.map (h.commute_z i g) φ
  commute hij g k := Commute.map (h.commute hij g k) φ

/-- It is enough to check the relations for the images under an injective homomorphism. -/
theorem of_map {φ : G →* H} (hφ : Function.Injective φ) (h : IsHeisenberg fun i g ↦ φ (f i g)) :
    IsHeisenberg f where
  p_mul_q i s := hφ (by simpa only [map_mul] using h.p_mul_q i s)
  commute_p_q i _ _ hst := hφ (by simpa only [map_mul] using (h.commute_p_q i hst).eq)
  commute_z i g := hφ (by simpa only [map_mul] using (h.commute_z i g).eq)
  commute hij g k := hφ (by simpa only [map_mul] using (h.commute hij g k).eq)

/-- We can replace the elements for the generators of one of the groups `Γᵢ`. -/
theorem update (h : IsHeisenberg f) (n : ℕ) {g : Gen n → G}
    (hpq : ∀ s, g (.p s) * g (.q s) = g (.q s) * g (.p s) * g .z)
    (hne : ∀ s t, s ≠ t → Commute (g (.p s)) (g (.q t))) (hz : ∀ x, Commute (g .z) (g x))
    (hfg : ∀ i, i ≠ n → ∀ x y, Commute (f i x) (g y)) : IsHeisenberg (Function.update f n g) where
  p_mul_q i s := by
    rcases eq_or_ne i n with rfl | hi
    · simpa only [Function.update_self] using hpq s
    · simpa only [Function.update_of_ne hi] using h.p_mul_q i s
  commute_p_q i s t hst := by
    rcases eq_or_ne i n with rfl | hi
    · simpa only [Function.update_self] using hne s t hst
    · simpa only [Function.update_of_ne hi] using h.commute_p_q i hst
  commute_z i x := by
    rcases eq_or_ne i n with rfl | hi
    · simpa only [Function.update_self] using hz x
    · simpa only [Function.update_of_ne hi] using h.commute_z i x
  commute {i j} hij x y := by
    rcases eq_or_ne i n with rfl | hi
    · simpa only [Function.update_self, Function.update_of_ne hij.symm] using
        (hfg j hij.symm y x).symm
    · rcases eq_or_ne j n with rfl | hj
      · simpa only [Function.update_self, Function.update_of_ne hi] using hfg i hi x y
      · simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using h.commute hij x y

end IsHeisenberg

/-- The product of the first `n` elements of a sequence. -/
def prodUpTo (f : ℕ → G) (n : ℕ) : G := ((List.range n).map f).prod

@[simp] theorem prodUpTo_zero (f : ℕ → G) : prodUpTo f 0 = 1 := rfl

theorem prodUpTo_succ (f : ℕ → G) (n : ℕ) : prodUpTo f (n + 1) = prodUpTo f n * f n := by
  simp [prodUpTo, List.range_succ]

theorem prodUpTo_congr {f f' : ℕ → G} {n : ℕ} (h : ∀ i < n, f i = f' i) :
    prodUpTo f n = prodUpTo f' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodUpTo_succ, prodUpTo_succ, ih fun i hi ↦ h i (by omega), h n (by omega)]

theorem map_prodUpTo {H : Type*} [Group H] (φ : G →* H) (f : ℕ → G) (n : ℕ) :
    φ (prodUpTo f n) = prodUpTo (fun i ↦ φ (f i)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [prodUpTo_succ, prodUpTo_succ, map_mul, ih]

/-- The image of the element `Zₙ = z₀ z₁ ⋯ zₙ₋₁`. -/
def centre (f : ∀ i, Gen i → G) (n : ℕ) : G := prodUpTo (fun i ↦ f i .z) n

theorem centre_succ (f : ∀ i, Gen i → G) (n : ℕ) :
    centre f (n + 1) = centre f n * f n .z := prodUpTo_succ _ n

/-- The sequence of the first `i` entries of `σ`. In the paper this is `σ|i`. -/
def restrict (σ : ℕ → Bool) (i : ℕ) : Fin i → Bool := fun j ↦ σ j

theorem restrict_eq_iff {σ τ : ℕ → Bool} {i : ℕ} :
    restrict σ i = restrict τ i ↔ ∀ j < i, σ j = τ j :=
  ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩, fun h ↦ funext fun j ↦ h j j.2⟩

theorem commute_prodUpTo {f : ℕ → G} {n : ℕ} {x : G} (h : ∀ i < n, Commute (f i) x) :
    Commute (prodUpTo f n) x := by
  induction n with
  | zero => exact Commute.one_left x
  | succ n ih =>
    rw [prodUpTo_succ]
    exact (ih fun i hi ↦ h i (by omega)).mul_left (h n (by omega))

/-- The elements `p_σ` and `q_τ` of the group `D` in the proof of Lemma 4.1 of the paper: their
commutator is the product of the elements `zᵢ` for all `i` with `σ|i = τ|i`. -/
theorem IsHeisenberg.prod_p_mul_prod_q {f : ∀ i, Gen i → G} (h : IsHeisenberg f)
    (σ τ : ℕ → Bool) (n : ℕ) :
    prodUpTo (fun i ↦ f i (.p (restrict σ i))) n * prodUpTo (fun i ↦ f i (.q (restrict τ i))) n =
      prodUpTo (fun i ↦ f i (.q (restrict τ i))) n * prodUpTo (fun i ↦ f i (.p (restrict σ i))) n *
        prodUpTo (fun i ↦ if restrict σ i = restrict τ i then f i .z else 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [prodUpTo_succ]
    set P := prodUpTo (fun i ↦ f i (.p (restrict σ i))) n
    set Q := prodUpTo (fun i ↦ f i (.q (restrict τ i))) n
    set Z := prodUpTo (fun i ↦ if restrict σ i = restrict τ i then f i .z else 1) n
    set p := f n (.p (restrict σ n))
    set q := f n (.q (restrict τ n))
    set z : G := if restrict σ n = restrict τ n then f n .z else 1 with hz
    -- the factors with the number `n` commute with the products of the others
    have h₁ (g : Gen n) : Commute Q (f n g) :=
      commute_prodUpTo fun i hi ↦ h.commute (by omega) _ g
    have h₂ (g : Gen n) : Commute P (f n g) :=
      commute_prodUpTo fun i hi ↦ h.commute (by omega) _ g
    have h₃ (g : Gen n) : Commute Z (f n g) := commute_prodUpTo fun i hi ↦ by
      split_ifs
      exacts [h.commute (by omega) _ g, Commute.one_left _]
    have h₄ : p * q = q * p * z := by
      by_cases hs : restrict σ n = restrict τ n
      · simp only [hz, hs, ite_true, p, q]
        exact h.p_mul_q n _
      · simp only [hz, hs, ite_false, mul_one]
        exact h.commute_p_q n hs
    have h₅ : Q * p = p * Q := (h₁ _).eq
    have h₆ : P * q = q * P := (h₂ _).eq
    have h₇ : Z * q = q * Z := (h₃ _).eq
    have h₈ : Z * p = p * Z := (h₃ _).eq
    calc P * p * (Q * q) = P * (p * Q) * q := by group
      _ = P * Q * (p * q) := by rw [← h₅]; group
      _ = Q * P * (Z * q) * p * z := by rw [ih, h₄]; group
      _ = Q * (P * q) * (Z * p) * z := by rw [h₇]; group
      _ = Q * q * (P * p) * (Z * z) := by rw [h₆, h₈]; group

/-! ### Actions on small sets -/

/-- **Lemma 4.1 of the paper**, without the groups `Γᵢ` and `D`. If `Z` is the commutator of `p σ`
and `q σ` for all `σ`, and if the commutator of `p σ` and `q τ` acts trivially on `X` for `σ ≠ τ`,
then `Z` acts trivially on `X`, provided that `X` has fewer than continuum many elements. -/
theorem smul_eq_of_commutator {X : Type*} [MulAction G X] (hX : #X < 𝔠)
    (p q : (ℕ → Bool) → G) {Z : G} (hZ : ∀ σ, p σ * q σ = q σ * p σ * Z)
    (h : ∀ σ τ, σ ≠ τ → ∃ t : G, (∀ x : X, t • x = x) ∧ p σ * q τ = q τ * p σ * t) (x : X) :
    Z • x = x := by
  let f : (ℕ → Bool) → X × X × X := fun σ => (p σ • x, q σ • x, q σ • p σ • x)
  have hf : ¬ Function.Injective f := fun hf => by
    have h₁ := lift_mk_le_lift_mk_of_injective hf
    have h₂ : #(X × X × X) < 𝔠 := by
      rw [mk_prod, mk_prod]
      simp only [lift_id]
      exact mul_lt_of_lt aleph0_le_continuum hX (mul_lt_of_lt aleph0_le_continuum hX hX)
    simp only [mk_pi, mk_bool, prod_const, lift_id, lift_uzero, mk_nat, two_power_aleph0,
      lift_continuum] at h₁
    exact absurd (h₁.trans_lt h₂) (lt_irrefl _)
  obtain ⟨σ, τ, hστ, hne⟩ : ∃ σ τ, f σ = f τ ∧ σ ≠ τ := by
    simpa [Function.Injective] using hf
  obtain ⟨hp, hq, hqp⟩ : p σ • x = p τ • x ∧ q σ • x = q τ • x ∧ q σ • p σ • x = q τ • p τ • x := by
    simpa [f] using hστ
  obtain ⟨t, ht, hpq⟩ := h σ τ hne
  have h₁ : (q σ * p σ) • Z • x = (q σ * p σ) • x := by
    calc (q σ * p σ) • Z • x = (p σ * q σ) • x := by rw [hZ, mul_smul _ Z]
      _ = (p σ * q τ) • x := by rw [mul_smul, hq, ← mul_smul]
      _ = (q τ * p σ) • x := by rw [hpq, mul_smul _ t, ht]
      _ = (q σ * p σ) • x := by rw [mul_smul, hp, ← hqp, ← mul_smul]
  exact smul_left_cancel _ h₁

/-! ### The ordered index set -/

section Index

variable {ι : Type*} [LinearOrder ι] [Finite ι]

/-- The ordered index set of the extension step: pairs of a vector and a number, with the
lexicographic order. The paper uses the lexicographic order of the group `Γᵢ`. -/
abbrev Index (ι : Type*) : Type _ := Lex (ι → ℤ) ×ₗ ℤ

/-- The automorphism `(a, b) ↦ (a, b + a s)`. -/
def Index.p (s : ι) : Index ι ≃o Index ι where
  toFun x := toLex ((ofLex x).1, (ofLex x).2 + ofLex (ofLex x).1 s)
  invFun x := toLex ((ofLex x).1, (ofLex x).2 - ofLex (ofLex x).1 s)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Prod.Lex.le_iff, ofLex_toLex]
    refine or_congr Iff.rfl (and_congr_right fun h => ?_)
    rw [h]
    exact add_le_add_iff_right _

/-- The automorphism `(a, b) ↦ (a + eₛ, b)`. -/
def Index.q (s : ι) : Index ι ≃o Index ι where
  toFun x := toLex ((ofLex x).1 + toLex (Pi.single s 1), (ofLex x).2)
  invFun x := toLex ((ofLex x).1 - toLex (Pi.single s 1), (ofLex x).2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Prod.Lex.le_iff, ofLex_toLex]
    simp

/-- The automorphism `(a, b) ↦ (a, b + 1)`. -/
def Index.z : Index ι ≃o Index ι where
  toFun x := toLex ((ofLex x).1, (ofLex x).2 + 1)
  invFun x := toLex ((ofLex x).1, (ofLex x).2 - 1)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Prod.Lex.le_iff, ofLex_toLex]
    simp

omit [Finite ι] in
theorem Index.lt_z (x : Index ι) : x < Index.z x := by
  simp [Index.z, Prod.Lex.lt_iff]

theorem Index.p_q (s : ι) (x : Index ι) :
    Index.p s (Index.q s x) = Index.z (Index.q s (Index.p s x)) := by
  refine congrArg toLex (Prod.ext rfl ?_)
  change (ofLex x).2 + (ofLex (ofLex x).1 s + (Pi.single s 1 : ι → ℤ) s) =
    (ofLex x).2 + ofLex (ofLex x).1 s + 1
  rw [Pi.single_eq_same, add_assoc]

theorem Index.p_q_of_ne {s t : ι} (h : s ≠ t) (x : Index ι) :
    Index.p s (Index.q t x) = Index.q t (Index.p s x) := by
  refine congrArg toLex (Prod.ext rfl ?_)
  change (ofLex x).2 + (ofLex (ofLex x).1 s + (Pi.single t 1 : ι → ℤ) s) =
    (ofLex x).2 + ofLex (ofLex x).1 s
  rw [Pi.single_eq_of_ne h, add_zero]

omit [Finite ι] in
theorem Index.p_z (s : ι) (x : Index ι) : Index.p s (Index.z x) = Index.z (Index.p s x) :=
  congrArg toLex (Prod.ext rfl (add_right_comm _ _ _))

theorem Index.q_z (s : ι) (x : Index ι) : Index.q s (Index.z x) = Index.z (Index.q s x) := rfl

end Index

end P0032
