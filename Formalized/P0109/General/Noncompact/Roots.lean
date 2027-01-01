module

public import Formalized.P0109.General.Noncompact.Exp
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Roots

Let `𝔰` be a finite-dimensional Lie algebra over a field `F` of characteristic zero with
a non-degenerate Killing form. Let `𝔞` be a maximal subspace of pairwise commuting split elements
(`IsMaxSplit`). The Lie algebra is the sum of the weight spaces `wt 𝔞 l`, where `l` is a linear
functional on `𝔞`. The *roots* are the functionals `l ≠ 0` with `wt 𝔞 l ≠ 0`.

The theorem of Jacobson and Morozov has a version for eigenvectors: an eigenvector `X ≠ 0` of `ad h`
for an eigenvalue `c ≠ 0` belongs to an `sl₂`-triple `(H, X, Y)` such that `H` commutes with `h`,
and `Y` is an eigenvector for `-c` (`exists_isSl2Triple_of_mem_eig`).
-/

@[expose] public section

open Set Module

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [LieRing 𝔰] [LieAlgebra F 𝔰]

/-! ### Maximal split abelian subspaces -/

/-- The subspace `𝔞` consists of pairwise commuting split elements, and it is maximal with this
property. -/
structure IsMaxSplit (𝔞 : Submodule F 𝔰) : Prop where
  isSplit : ∀ x ∈ 𝔞, IsSplit F x
  lie_eq_zero : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0
  mem_of_lie_eq_zero : ∀ y, IsSplit F y → (∀ x ∈ 𝔞, ⁅x, y⁆ = 0) → y ∈ 𝔞

/-- The sum of two commuting split elements is split. -/
theorem IsSplit.add [Module.Finite F 𝔰] {x y : 𝔰} (hx : IsSplit F x) (hy : IsSplit F y)
    (hxy : ⁅x, y⁆ = 0) : IsSplit F (x + y) := by
  refine eq_top_iff.2 (hx ▸ fun v hv => ?_)
  induction hv using eig_induction with
  | zero => exact zero_mem _
  | add v w _ _ hv hw => exact add_mem hv hw
  | hom a _ v hv =>
    -- The eigenspace of `ad x` is invariant under `ad y`.
    have h₁ : eig x {a} = ⨆ b, eig x {a} ⊓ (LieAlgebra.ad F 𝔰 y).eigenspace b := by
      refine Submodule.eq_iSup_inf_genEigenspace 1 (fun w hw => ?_) ?_
      · rw [mem_eig_singleton] at hw ⊢
        rw [LieAlgebra.ad_apply, leibniz_lie, hxy, zero_lie, zero_add, hw, lie_smul]
      · rw [← hy, eig]
        simp [Module.End.eigenspace]
    have h₂ : v ∈ ⨆ b, eig x {a} ⊓ (LieAlgebra.ad F 𝔰 y).eigenspace b :=
      h₁ ▸ mem_eig_singleton.2 hv
    refine (iSup_le fun b w hw => ?_ : _ ≤ eig (x + y) (univ : Set F)) h₂
    refine mem_eig_of_lie (c := a + b) (mem_univ _) ?_
    have h₃ : ⁅y, w⁆ = b • w := Module.End.mem_eigenspace_iff.1 hw.2
    rw [add_lie, mem_eig_singleton.1 hw.1, h₃, add_smul]

/-- Every split element lies in a maximal split abelian subspace. -/
theorem exists_isMaxSplit [Module.Finite F 𝔰] {h : 𝔰} (hh : IsSplit F h) :
    ∃ 𝔞 : Submodule F 𝔰, IsMaxSplit 𝔞 ∧ h ∈ 𝔞 := by
  let P : Submodule F 𝔰 → Prop := fun 𝔞 =>
    ((∀ x ∈ 𝔞, IsSplit F x) ∧ ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) ∧ h ∈ 𝔞
  have h₀ : P (Submodule.span F {h}) := by
    refine ⟨⟨fun x hx => ?_, fun x hx y hy => ?_⟩, Submodule.mem_span_singleton_self h⟩
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact hh.smul t
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp
  obtain ⟨𝔞, h𝔞, hmax⟩ := wellFounded_gt.has_min {𝔞 | P 𝔞} ⟨_, h₀⟩
  refine ⟨𝔞, ⟨h𝔞.1.1, h𝔞.1.2, fun y hy hy' => ?_⟩, h𝔞.2⟩
  by_contra hy𝔞
  refine hmax (𝔞 ⊔ Submodule.span F {y}) ⟨⟨fun x hx => ?_, fun x hx z hz => ?_⟩,
    Submodule.mem_sup_left h𝔞.2⟩ ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact (h𝔞.1.1 a ha).add (hy.smul t) (by rw [lie_smul, hy' a ha, smul_zero])
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hb'
    have h₁ : ⁅y, a'⁆ = 0 := by rw [← lie_skew, hy' a' ha', neg_zero]
    simp [h𝔞.1.2 a ha a' ha', hy' a ha, h₁]
  · refine lt_of_le_of_ne le_sup_left fun h₁ => hy𝔞 ?_
    rw [h₁]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)

/-! ### Weight spaces -/

/-- The weight space of a linear functional `l` on `𝔞`: every element `x` of `𝔞` acts on it as the
scalar `l x`. -/
def wt (𝔞 : Submodule F 𝔰) (l : Dual F 𝔞) : Submodule F 𝔰 where
  carrier := {v | ∀ x : 𝔞, ⁅(x : 𝔰), v⁆ = l x • v}
  zero_mem' x := by simp
  add_mem' hv hw x := by rw [lie_add, hv x, hw x, smul_add]
  smul_mem' t v hv x := by rw [lie_smul, hv x, smul_comm]

variable {𝔞 : Submodule F 𝔰}

theorem mem_wt {l : Dual F 𝔞} {v : 𝔰} : v ∈ wt 𝔞 l ↔ ∀ x : 𝔞, ⁅(x : 𝔰), v⁆ = l x • v := Iff.rfl

theorem lie_mem_wt {l m : Dual F 𝔞} {v w : 𝔰} (hv : v ∈ wt 𝔞 l) (hw : w ∈ wt 𝔞 m) :
    ⁅v, w⁆ ∈ wt 𝔞 (l + m) := fun x => by
  rw [leibniz_lie, hv x, hw x, smul_lie, lie_smul, LinearMap.add_apply, add_smul]

/-- The adjoint action of the elements of `𝔞`. -/
private def adL (𝔞 : Submodule F 𝔰) : 𝔞 →ₗ[F] Module.End F 𝔰 :=
  (LieAlgebra.ad F 𝔰 : 𝔰 →ₗ[F] Module.End F 𝔰) ∘ₗ 𝔞.subtype

private theorem commute_adL (h𝔞 : IsMaxSplit 𝔞) (x y : 𝔞) : Commute (adL 𝔞 x) (adL 𝔞 y) := by
  refine LinearMap.ext fun v => ?_
  change ⁅(x : 𝔰), ⁅(y : 𝔰), v⁆⁆ = ⁅(y : 𝔰), ⁅(x : 𝔰), v⁆⁆
  rw [leibniz_lie, h𝔞.lie_eq_zero _ x.2 _ y.2, zero_lie, zero_add]

private theorem wt_le (l : Dual F 𝔞) : wt 𝔞 l ≤ ⨅ x, (adL 𝔞 x).maxGenEigenspace (l x) :=
  le_iInf fun x _ hv => Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.2 (hv x))

/-- The weight spaces are independent. -/
theorem IsMaxSplit.iSupIndep_wt (h𝔞 : IsMaxSplit 𝔞) : iSupIndep (wt 𝔞) := by
  have h₁ := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (adL 𝔞)
    fun x y c => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_adL h𝔞 y x) c
  exact (h₁.comp (f := fun l : Dual F 𝔞 => (l : 𝔞 → F)) DFunLike.coe_injective).mono wt_le

variable [Module.Finite F 𝔰]

/-- The Lie algebra is the sum of the weight spaces. -/
theorem IsMaxSplit.iSup_wt (h𝔞 : IsMaxSplit 𝔞) : ⨆ l, wt 𝔞 l = ⊤ := by
  have hsplit : ∀ x : 𝔞, ⨆ c, (adL 𝔞 x).eigenspace c = ⊤ := fun x => by
    have h₁ := h𝔞.isSplit x x.2
    have h₂ : ⨆ c, (LieAlgebra.ad F 𝔰 (x : 𝔰)).eigenspace c = ⊤ := by
      rw [IsSplit, eig] at h₁
      simpa using h₁
    exact h₂
  have h₁ := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (adL 𝔞) (fun x y _ => commute_adL h𝔞 x y) fun x => top_unique ((hsplit x).ge.trans
      (iSup_mono fun c => Module.End.eigenspace_le_maxGenEigenspace))
  refine top_unique (h₁.ge.trans (iSup_le fun χ => ?_))
  by_cases hχ : ⨅ x, (adL 𝔞 x).maxGenEigenspace (χ x) = ⊥
  · rw [hχ]
    exact bot_le
  let l : Dual F 𝔞 :=
    { toFun := χ
      map_add' := Module.End.map_add_of_iInf_genEigenspace_ne_bot_of_commute (adL 𝔞) χ ⊤ hχ
        fun x y => commute_adL h𝔞 x y
      map_smul' := Module.End.map_smul_of_iInf_genEigenspace_ne_bot (adL 𝔞) χ ⊤ hχ }
  refine le_trans (fun v hv x => ?_) (le_iSup (wt 𝔞) l)
  have h₂ := (Submodule.mem_iInf _).1 hv x
  have h₃ := (TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (hsplit x)).isFinitelySemisimple
  rw [h₃.maxGenEigenspace_eq_eigenspace] at h₂
  exact Module.End.mem_eigenspace_iff.1 h₂

/-- There are only finitely many weights. -/
theorem IsMaxSplit.finite_wt (h𝔞 : IsMaxSplit 𝔞) : {l | wt 𝔞 l ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep h𝔞.iSupIndep_wt

/-! ### Homogeneous `sl₂`-triples -/

section Triples

variable [CharZero F] {H X Y : 𝔰}

/-- The semisimple element of an `sl₂`-triple is split. -/
theorem isSplit_of_isSl2Triple (t : IsSl2Triple H X Y) : IsSplit F H := by
  have h₁ : ⨆ c, (LieAlgebra.ad F 𝔰 H).eigenspace c = ⊤ := TauCeti.iSup_eigenspace_toEnd_eq_top t
  rw [IsSplit, eig]
  simpa using h₁

variable [LieAlgebra.IsKilling F 𝔰]

/-- **The graded theorem of Jacobson and Morozov.** Let `h` be a split element, and let `X ≠ 0` be
an eigenvector of `ad h` for the eigenvalue `c ≠ 0`. Then there is an `sl₂`-triple `(H, X, Y)` such
that `H` commutes with `h` and `Y` is an eigenvector for the eigenvalue `-c`. -/
theorem exists_isSl2Triple_of_mem_eig {h : 𝔰} (hh : IsSplit F h) {c : F} (hc : c ≠ 0)
    (hX : X ∈ eig h {c}) (hX0 : X ≠ 0) :
    ∃ H Y, IsSl2Triple H X Y ∧ ⁅h, H⁆ = 0 ∧ Y ∈ eig h {-c} := by
  have hnil := isNilpotent_ad_of_mem_eig hc hX
  have hsplit : ∀ (a : F) (v : 𝔰), ∃ v₀ ∈ eig h {a}, ∃ v₁ ∈ eig h ({a}ᶜ : Set F), v₀ + v₁ = v :=
    fun a v => exists_add_of_mem_eig (union_compl_self _).ge (hh ▸ Submodule.mem_top)
  have hzero : ∀ {a : F} {v : 𝔰}, v ∈ eig h {a} → v ∈ eig h ({a}ᶜ : Set F) → v = 0 :=
    fun {a v} hv hv' => Submodule.disjoint_def.1 (disjoint_eig disjoint_compl_right) v hv hv'
  -- The semisimple element.
  obtain ⟨H', ⟨y, hy⟩, hH'⟩ := TauCeti.exists_mem_range_ad_lie_eq_two_nsmul_of_isNilpotent_ad hnil
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hsplit (-c) y
  have hy' : H' = ⁅X, y₀⁆ + ⁅X, y₁⁆ := by rw [← lie_add]; exact hy.symm
  let H := ⁅X, y₀⁆
  have hH0 : H ∈ eig h {(0 : F)} := lie_mem_eig hX hy₀ (by simp)
  have hHX : ⁅H, X⁆ = 2 • X := by
    have h₁ : 2 • X - ⁅H, X⁆ = ⁅⁅X, y₁⁆, X⁆ := by
      rw [← hH', hy', add_lie, add_sub_cancel_left]
    refine (sub_eq_zero.1 (hzero (a := c) ?_ ?_)).symm
    · exact sub_mem (Submodule.smul_of_tower_mem _ 2 hX)
        (lie_mem_eig hH0 hX (by simp))
    · rw [h₁]
      refine lie_mem_eig (J := {c}) (lie_mem_eig (K := {b | b ≠ 0}) hX hy₁ ?_) hX ?_
      · intro a ha b hb hab
        refine hb ?_
        rw [mem_singleton_iff.1 ha] at hab
        exact (neg_eq_of_add_eq_zero_right hab).symm
      · intro a ha b hb hab
        rw [mem_singleton_iff.1 hb] at hab
        exact ha (by simpa using hab)
  have hH0' : H ≠ 0 := fun h₀ => by
    have h₁ : (2 : F) • X = 0 := by rw [two_smul, ← two_nsmul, ← hHX, h₀, zero_lie]
    exact hX0 ((smul_eq_zero_iff_right two_ne_zero).1 h₁)
  -- The nilpotent element.
  obtain ⟨Y', t, -⟩ := TauCeti.existsUnique_isSl2Triple_of_isNilpotent_ad hnil hHX ⟨y₀, rfl⟩ hH0'
  obtain ⟨Y, hY, Y₁, hY₁, rfl⟩ := hsplit (-c) Y'
  refine ⟨H, Y, ⟨hH0', ?_, hHX, ?_⟩, by simpa using mem_eig_singleton.1 hH0, hY⟩
  · have h₁ : ⁅X, Y⁆ - H = -⁅X, Y₁⁆ := by
      rw [← t.lie_e_f, lie_add]
      abel
    refine sub_eq_zero.1 (hzero (a := 0) (sub_mem (lie_mem_eig hX hY (by simp)) hH0) ?_)
    rw [h₁]
    refine neg_mem (lie_mem_eig hX hY₁ ?_)
    intro a ha b hb hab
    rw [mem_singleton_iff.1 ha] at hab
    exact hb (neg_eq_of_add_eq_zero_right hab).symm
  · have h₁ : ⁅H, Y⁆ + 2 • Y = -(⁅H, Y₁⁆ + 2 • Y₁) := by
      have h₂ := t.lie_h_f_nsmul
      rw [lie_add, smul_add, neg_add] at h₂
      rw [eq_neg_iff_add_eq_zero]
      have h₃ : ⁅H, Y⁆ + 2 • Y + (⁅H, Y₁⁆ + 2 • Y₁) = ⁅H, Y⁆ + ⁅H, Y₁⁆ + (2 • Y + 2 • Y₁) := by abel
      rw [h₃, h₂]
      abel
    refine eq_neg_of_add_eq_zero_left (hzero (a := -c)
      (add_mem (lie_mem_eig hH0 hY (by simp)) (Submodule.smul_of_tower_mem _ 2 hY)) ?_)
    rw [h₁]
    exact neg_mem (add_mem (lie_mem_eig hH0 hY₁ (by simp)) (Submodule.smul_of_tower_mem _ 2 hY₁))

end Triples

end P0109.Noncompact
