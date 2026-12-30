module

public import Formalized.P0038.Field.Evaluation
public import Formalized.Vendor.ClareLabMath.B0177.Statements.Main
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The rank function of a triangular ring

Let `P` and `Q` be division rings and `N` a `(P, Q)`-bimodule. The triangular ring `T` consists of
the triples `(p, b, q)`, multiplied by `(p, b, q) (p', b', q') = (p p', p b' + b q', q q')`.
It is realized here as the square zero extension of `P × Q` by `N`, on which `P × Q` acts from the
left through `P` and from the right through `Q`.

A matrix over `T` with `m` rows and `n` columns is a triple `(A, B, C)` of matrices over `P`, `N`
and `Q`. A *zero block* of it consists of a subspace `H` of the left space `P ^ m` of rows and of a
subspace `W` of the right space `Q ^ n` of columns with `H A = 0`, `C W = 0` and `H B W = 0`. The
number `codim H + codim W` is the cost of the zero block. Half of the least cost of a zero block is
a Sylvester matrix rank on `T`. This file proves the inequalities for products and for block
matrices, and `Formalized.P0038.Field.TriangularRank` the rest.

Right spaces over `Q` are written as left spaces over `Qᵐᵒᵖ`, so columns over `Q` are elements of
`Fin n → Qᵐᵒᵖ`.
-/

@[expose] public section

namespace P0038

open MulOpposite Matrix Module

namespace Triangular

section Dimension

variable {K M M' M'' : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] [AddCommGroup M''] [Module K M''] [FiniteDimensional K M]

/-- The codimension of an inverse image is at most the codimension of the subspace. -/
theorem finrank_quotient_comap_le (g : M' →ₗ[K] M) (S : Submodule K M) :
    finrank K (M' ⧸ S.comap g) ≤ finrank K (M ⧸ S) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := (S.comap g).mapQ S g le_rfl) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]

/-- The codimension of an intersection is at most the sum of the codimensions. -/
theorem finrank_quotient_inf_le (S S' : Submodule K M) :
    finrank K (M ⧸ S ⊓ S') ≤ finrank K (M ⧸ S) + finrank K (M ⧸ S') := by
  have h₁ := S.finrank_quotient_add_finrank
  have h₂ := S'.finrank_quotient_add_finrank
  have h₃ := (S ⊓ S').finrank_quotient_add_finrank
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq S S'
  have h₅ := (S ⊔ S').finrank_le
  omega

/-- Let `p` and `q` be the two projections of a product. The codimension of a subspace `S` is the
sum of the codimensions of the image of `S` under `p` and of the part of `S` in the kernel of
`p`, seen by `q`. -/
theorem finrank_quotient_map_add [FiniteDimensional K M'] [FiniteDimensional K M'']
    (p : M →ₗ[K] M') (q : M →ₗ[K] M'') (hpq : Function.Bijective (p.prod q)) (S : Submodule K M) :
    finrank K (M' ⧸ S.map p) + finrank K (M'' ⧸ (S ⊓ LinearMap.ker p).map q) =
      finrank K (M ⧸ S) := by
  have h₁ := (LinearEquiv.ofBijective _ hpq).finrank_eq
  rw [Module.finrank_prod] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker (p.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h₂
  have h₃ : finrank K ((S ⊓ LinearMap.ker p).map q) =
      finrank K (S ⊓ LinearMap.ker p : Submodule K M) := by
    rw [← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj fun x y h => Subtype.ext (hpq.1 (Prod.ext ?_ h))
    exact (LinearMap.mem_ker.1 x.2.2).trans (LinearMap.mem_ker.1 y.2.2).symm
  have h₄ := (S.map p).finrank_quotient_add_finrank
  have h₅ := ((S ⊓ LinearMap.ker p).map q).finrank_quotient_add_finrank
  have h₆ := S.finrank_quotient_add_finrank
  omega

/-- A vector of length `m + n` is a pair of vectors of length `m` and `n`. -/
theorem bijective_restrict {m n : ℕ} :
    Function.Bijective ((LinearMap.funLeft K K (Fin.castAdd n)).prod
      (LinearMap.funLeft K K (Fin.natAdd m)) : (Fin (m + n) → K) → _) := by
  refine ⟨fun x y h => ?_, fun z => ⟨Fin.append z.1 z.2, ?_⟩⟩
  · ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i
  · refine Prod.ext ?_ ?_
    · ext i
      simp [LinearMap.funLeft_apply]
    · ext i
      simp [LinearMap.funLeft_apply]

theorem bijective_restrict' {m n : ℕ} :
    Function.Bijective ((LinearMap.funLeft K K (Fin.natAdd m)).prod
      (LinearMap.funLeft K K (Fin.castAdd n)) : (Fin (m + n) → K) → _) :=
  Prod.swap_bijective.comp bijective_restrict

end Dimension

end Triangular

variable {P Q N : Type*} [DivisionRing P] [DivisionRing Q] [AddCommGroup N] [Module P N]
  [Module Qᵐᵒᵖ N]

namespace Triangular

/-- `P × Q` acts on `N` from the left through `P`. -/
scoped instance leftModule : Module (P × Q) N := Module.compHom N (RingHom.fst P Q)

/-- `P × Q` acts on `N` from the right through `Q`. -/
scoped instance rightModule : Module (P × Q)ᵐᵒᵖ N := Module.compHom N (RingHom.op (RingHom.snd P Q))

/-- The two actions of `P × Q` on `N` commute. -/
scoped instance smulCommClass [SMulCommClass P Qᵐᵒᵖ N] : SMulCommClass (P × Q) (P × Q)ᵐᵒᵖ N :=
  ⟨fun x y n => smul_comm x.1 (op y.unop.2) n⟩

end Triangular

open Triangular

variable (P Q N) in
/-- The triangular ring of the triples `(p, b, q)`, where `p` is in `P`, `b` is in the bimodule `N`
and `q` is in `Q`. -/
abbrev Triangular := TrivSqZeroExt (P × Q) N

namespace Triangular

variable {m n k s t : ℕ}

/-- The `P`-component of a matrix over the triangular ring. -/
def matP (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) : Matrix (Fin m) (Fin n) P :=
  Matrix.of fun i j => (X i j).fst.1

/-- The transpose of the `Q`-component of a matrix over the triangular ring, as a matrix over the
opposite ring. -/
def matQ (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) : Matrix (Fin n) (Fin m) Qᵐᵒᵖ :=
  Matrix.of fun j i => op (X i j).fst.2

/-- The value `x B y` of the `N`-component `B` of a matrix at a row `x` and a column `y`. -/
def form (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) (x : Fin m → P) (y : Fin n → Qᵐᵒᵖ) : N :=
  ∑ i, ∑ j, x i • y j • (X i j).snd

theorem matP_mul (X : Matrix (Fin m) (Fin k) (Triangular P Q N))
    (Y : Matrix (Fin k) (Fin n) (Triangular P Q N)) : matP (X * Y) = matP X * matP Y := by
  ext i j
  simp [matP, Matrix.mul_apply, TrivSqZeroExt.fst_sum, Prod.fst_sum]

theorem matQ_mul (X : Matrix (Fin m) (Fin k) (Triangular P Q N))
    (Y : Matrix (Fin k) (Fin n) (Triangular P Q N)) : matQ (X * Y) = matQ Y * matQ X := by
  ext i j
  simp [matQ, Matrix.mul_apply, TrivSqZeroExt.fst_sum, Prod.snd_sum]

omit [Module P N] [Module Qᵐᵒᵖ N] in
@[simp]
theorem matP_zero : matP (0 : Matrix (Fin m) (Fin n) (Triangular P Q N)) = 0 := rfl

omit [Module P N] [Module Qᵐᵒᵖ N] in
@[simp]
theorem matQ_zero : matQ (0 : Matrix (Fin m) (Fin n) (Triangular P Q N)) = 0 := rfl

@[simp]
theorem form_zero (x : Fin m → P) (y : Fin n → Qᵐᵒᵖ) :
    form (0 : Matrix (Fin m) (Fin n) (Triangular P Q N)) x y = 0 := by
  simp [form]

@[simp]
theorem form_zero_left (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) (y : Fin n → Qᵐᵒᵖ) :
    form X 0 y = 0 := by
  simp [form]

@[simp]
theorem form_zero_right (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) (x : Fin m → P) :
    form X x 0 = 0 := by
  simp [form]

theorem form_mul [SMulCommClass P Qᵐᵒᵖ N]
    (X : Matrix (Fin m) (Fin k) (Triangular P Q N))
    (Y : Matrix (Fin k) (Fin n) (Triangular P Q N)) (x : Fin m → P) (y : Fin n → Qᵐᵒᵖ) :
    form (X * Y) x y = form Y (x ᵥ* matP X) y + form X x (y ᵥ* matQ Y) := by
  have h (i : Fin m) (j : Fin n) : x i • y j • ((X * Y) i j).snd =
      ∑ l, (x i * (X i l).fst.1) • y j • (Y l j).snd +
        ∑ l, x i • (y j * op (Y l j).fst.2) • (X i l).snd := by
    rw [Matrix.mul_apply, TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [TrivSqZeroExt.snd_mul, smul_add, smul_add, mul_smul, mul_smul,
      smul_comm (X i l).fst.1 (y j)]
    rfl
  simp only [form, h, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.vecMul, dotProduct, matP, Matrix.of_apply, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.vecMul, dotProduct, matQ, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_comm

/-- `H` and `W` form a zero block of the matrix `X = (A, B, C)` over the triangular ring: `H A = 0`,
`C W = 0` and `H B W = 0`. -/
structure IsZeroBlock (X : Matrix (Fin m) (Fin n) (Triangular P Q N))
    (H : Submodule P (Fin m → P)) (W : Submodule Qᵐᵒᵖ (Fin n → Qᵐᵒᵖ)) : Prop where
  left : ∀ x ∈ H, x ᵥ* matP X = 0
  right : ∀ y ∈ W, y ᵥ* matQ X = 0
  middle : ∀ x ∈ H, ∀ y ∈ W, form X x y = 0

/-- The least cost of a zero block of a matrix over the triangular ring. -/
noncomputable def cost (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) : ℕ :=
  sInf {c | ∃ H W, IsZeroBlock X H W ∧
    finrank P ((Fin m → P) ⧸ H) + finrank Qᵐᵒᵖ ((Fin n → Qᵐᵒᵖ) ⧸ W) = c}

theorem IsZeroBlock.cost_le {X : Matrix (Fin m) (Fin n) (Triangular P Q N)}
    {H : Submodule P (Fin m → P)} {W : Submodule Qᵐᵒᵖ (Fin n → Qᵐᵒᵖ)} (h : IsZeroBlock X H W) :
    cost X ≤ finrank P ((Fin m → P) ⧸ H) + finrank Qᵐᵒᵖ ((Fin n → Qᵐᵒᵖ) ⧸ W) :=
  Nat.sInf_le ⟨H, W, h, rfl⟩

theorem exists_isZeroBlock (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) :
    ∃ H W, IsZeroBlock X H W ∧
      finrank P ((Fin m → P) ⧸ H) + finrank Qᵐᵒᵖ ((Fin n → Qᵐᵒᵖ) ⧸ W) = cost X := by
  refine Nat.sInf_mem (s := {c | ∃ H W, IsZeroBlock X H W ∧
    finrank P ((Fin m → P) ⧸ H) + finrank Qᵐᵒᵖ ((Fin n → Qᵐᵒᵖ) ⧸ W) = c}) ⟨_, ⊥, ⊥, ?_, rfl⟩
  constructor
  · rintro x rfl
    exact Matrix.zero_vecMul _
  · rintro y rfl
    exact Matrix.zero_vecMul _
  · rintro x rfl y -
    simp [form]

section Blocks

variable (X : Matrix (Fin m) (Fin n) (Triangular P Q N))
  (Z : Matrix (Fin m) (Fin t) (Triangular P Q N)) (Y : Matrix (Fin s) (Fin t) (Triangular P Q N))

omit [Module P N] [Module Qᵐᵒᵖ N] in
theorem vecMul_matP_castAdd (x : Fin (m + s) → P) (j : Fin n) :
    (x ᵥ* matP (B0177.upperTriangular X Z Y)) (Fin.castAdd t j) =
      ((x ∘ Fin.castAdd s) ᵥ* matP X) j := by
  simp [Matrix.vecMul, dotProduct, matP, Fin.sum_univ_add, B0177.upperTriangular]

omit [Module P N] [Module Qᵐᵒᵖ N] in
theorem vecMul_matP_natAdd (x : Fin (m + s) → P) (j : Fin t) :
    (x ᵥ* matP (B0177.upperTriangular X Z Y)) (Fin.natAdd n j) =
      ((x ∘ Fin.castAdd s) ᵥ* matP Z) j + ((x ∘ Fin.natAdd m) ᵥ* matP Y) j := by
  simp [Matrix.vecMul, dotProduct, matP, Fin.sum_univ_add, B0177.upperTriangular]

omit [Module P N] [Module Qᵐᵒᵖ N] in
theorem vecMul_matQ_castAdd (y : Fin (n + t) → Qᵐᵒᵖ) (i : Fin m) :
    (y ᵥ* matQ (B0177.upperTriangular X Z Y)) (Fin.castAdd s i) =
      ((y ∘ Fin.castAdd t) ᵥ* matQ X) i + ((y ∘ Fin.natAdd n) ᵥ* matQ Z) i := by
  simp [Matrix.vecMul, dotProduct, matQ, Fin.sum_univ_add, B0177.upperTriangular]

omit [Module P N] [Module Qᵐᵒᵖ N] in
theorem vecMul_matQ_natAdd (y : Fin (n + t) → Qᵐᵒᵖ) (i : Fin s) :
    (y ᵥ* matQ (B0177.upperTriangular X Z Y)) (Fin.natAdd m i) =
      ((y ∘ Fin.natAdd n) ᵥ* matQ Y) i := by
  simp [Matrix.vecMul, dotProduct, matQ, Fin.sum_univ_add, B0177.upperTriangular]

theorem form_upperTriangular (x : Fin (m + s) → P) (y : Fin (n + t) → Qᵐᵒᵖ) :
    form (B0177.upperTriangular X Z Y) x y =
      form X (x ∘ Fin.castAdd s) (y ∘ Fin.castAdd t) +
        form Z (x ∘ Fin.castAdd s) (y ∘ Fin.natAdd n) +
          form Y (x ∘ Fin.natAdd m) (y ∘ Fin.natAdd n) := by
  simp [form, Fin.sum_univ_add, B0177.upperTriangular, Finset.sum_add_distrib, add_assoc]

/-- The cost of a block triangular matrix is at least the sum of the costs of the diagonal
blocks. -/
theorem cost_add_cost_le : cost X + cost Y ≤ cost (B0177.upperTriangular X Z Y) := by
  obtain ⟨H, W, h, hc⟩ := exists_isZeroBlock (B0177.upperTriangular X Z Y)
  have hH := finrank_quotient_map_add (LinearMap.funLeft P P (Fin.castAdd s))
    (LinearMap.funLeft P P (Fin.natAdd m)) bijective_restrict H
  have hW := finrank_quotient_map_add (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.natAdd n))
    (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.castAdd t)) bijective_restrict' W
  have hX : IsZeroBlock X (H.map (LinearMap.funLeft P P (Fin.castAdd s)))
      ((W ⊓ LinearMap.ker (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.natAdd n))).map
        (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.castAdd t))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      ext j
      exact (vecMul_matP_castAdd X Z Y x j).symm.trans (congrFun (h.left x hx) _)
    · rintro _ ⟨y, ⟨hy, hy₂⟩, rfl⟩
      ext i
      have h₁ := (vecMul_matQ_castAdd X Z Y y i).symm.trans (congrFun (h.right y hy) _)
      have hy₂ : y ∘ Fin.natAdd n = 0 := hy₂
      rw [hy₂, Matrix.zero_vecMul, Pi.zero_apply, add_zero] at h₁
      exact h₁
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, ⟨hy, hy₂⟩, rfl⟩
      have h₁ := (form_upperTriangular X Z Y x y).symm.trans (h.middle x hx y hy)
      have hy₂ : y ∘ Fin.natAdd n = 0 := hy₂
      rw [hy₂, form_zero_right, form_zero_right, add_zero, add_zero] at h₁
      exact h₁
  have hY : IsZeroBlock Y ((H ⊓ LinearMap.ker (LinearMap.funLeft P P (Fin.castAdd s))).map
      (LinearMap.funLeft P P (Fin.natAdd m)))
        (W.map (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.natAdd n))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, ⟨hx, hx₁⟩, rfl⟩
      ext j
      have h₁ := (vecMul_matP_natAdd X Z Y x j).symm.trans (congrFun (h.left x hx) _)
      have hx₁ : x ∘ Fin.castAdd s = 0 := hx₁
      rw [hx₁, Matrix.zero_vecMul, Pi.zero_apply, zero_add] at h₁
      exact h₁
    · rintro _ ⟨y, hy, rfl⟩
      ext i
      exact (vecMul_matQ_natAdd X Z Y y i).symm.trans (congrFun (h.right y hy) _)
    · rintro _ ⟨x, ⟨hx, hx₁⟩, rfl⟩ _ ⟨y, hy, rfl⟩
      have h₁ := (form_upperTriangular X Z Y x y).symm.trans (h.middle x hx y hy)
      have hx₁ : x ∘ Fin.castAdd s = 0 := hx₁
      rw [hx₁, form_zero_left, form_zero_left, add_zero, zero_add] at h₁
      exact h₁
  have := hX.cost_le
  have := hY.cost_le
  omega

/-- The cost of a block diagonal matrix is at most the sum of the costs of the blocks. -/
theorem cost_directSum_le : cost (B0177.directSum X Y) ≤ cost X + cost Y := by
  obtain ⟨H₁, W₁, h₁, hc₁⟩ := exists_isZeroBlock X
  obtain ⟨H₂, W₂, h₂, hc₂⟩ := exists_isZeroBlock Y
  have h : IsZeroBlock (B0177.upperTriangular X 0 Y)
      (H₁.comap (LinearMap.funLeft P P (Fin.castAdd s)) ⊓
        H₂.comap (LinearMap.funLeft P P (Fin.natAdd m)))
      (W₁.comap (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.castAdd t)) ⊓
        W₂.comap (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.natAdd n))) := by
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx y hy => ?_⟩
    · ext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [vecMul_matP_castAdd]
        exact congrFun (h₁.left _ hx.1) j
      · rw [vecMul_matP_natAdd, matP_zero, Matrix.vecMul_zero, Pi.zero_apply, zero_add]
        exact congrFun (h₂.left _ hx.2) j
    · ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [vecMul_matQ_castAdd, matQ_zero, Matrix.vecMul_zero, Pi.zero_apply, add_zero]
        exact congrFun (h₁.right _ hy.1) i
      · rw [vecMul_matQ_natAdd]
        exact congrFun (h₂.right _ hy.2) i
    · rw [form_upperTriangular, form_zero, add_zero]
      exact (congrArg₂ (· + ·) (h₁.middle _ hx.1 _ hy.1) (h₂.middle _ hx.2 _ hy.2)).trans
        (add_zero 0)
  have hH := finrank_quotient_inf_le (H₁.comap (LinearMap.funLeft P P (Fin.castAdd s)))
    (H₂.comap (LinearMap.funLeft P P (Fin.natAdd m)))
  have hW := finrank_quotient_inf_le (W₁.comap (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.castAdd t)))
    (W₂.comap (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.natAdd n)))
  have := finrank_quotient_comap_le (LinearMap.funLeft P P (Fin.castAdd s)) H₁
  have := finrank_quotient_comap_le (LinearMap.funLeft P P (Fin.natAdd m)) H₂
  have := finrank_quotient_comap_le (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.castAdd t)) W₁
  have := finrank_quotient_comap_le (LinearMap.funLeft Qᵐᵒᵖ Qᵐᵒᵖ (Fin.natAdd n)) W₂
  have : cost (B0177.directSum X Y) ≤ _ := h.cost_le
  omega

end Blocks

variable [SMulCommClass P Qᵐᵒᵖ N]

theorem cost_mul_le_left (X : Matrix (Fin m) (Fin k) (Triangular P Q N))
    (Y : Matrix (Fin k) (Fin n) (Triangular P Q N)) : cost (X * Y) ≤ cost X := by
  obtain ⟨H, W, h, hc⟩ := exists_isZeroBlock X
  refine (IsZeroBlock.cost_le (H := H) (W := W.comap (matQ Y).vecMulLinear) ⟨?_, ?_, ?_⟩).trans
    ((Nat.add_le_add_left (finrank_quotient_comap_le _ W) _).trans_eq hc)
  · intro x hx
    rw [matP_mul, ← Matrix.vecMul_vecMul, h.left x hx, Matrix.zero_vecMul]
  · intro y hy
    rw [matQ_mul, ← Matrix.vecMul_vecMul]
    exact h.right _ hy
  · intro x hx y hy
    rw [form_mul, h.left x hx, form_zero_left, zero_add]
    exact h.middle x hx _ hy

theorem cost_mul_le_right (X : Matrix (Fin m) (Fin k) (Triangular P Q N))
    (Y : Matrix (Fin k) (Fin n) (Triangular P Q N)) : cost (X * Y) ≤ cost Y := by
  obtain ⟨H, W, h, hc⟩ := exists_isZeroBlock Y
  refine (IsZeroBlock.cost_le (H := H.comap (matP X).vecMulLinear) (W := W) ⟨?_, ?_, ?_⟩).trans
    ((Nat.add_le_add_right (finrank_quotient_comap_le _ H) _).trans_eq hc)
  · intro x hx
    rw [matP_mul, ← Matrix.vecMul_vecMul]
    exact h.left _ hx
  · intro y hy
    rw [matQ_mul, ← Matrix.vecMul_vecMul, h.right y hy, Matrix.zero_vecMul]
  · intro x hx y hy
    rw [form_mul, h.right y hy, form_zero_right, add_zero]
    exact h.middle _ hx y hy

end Triangular

end P0038
