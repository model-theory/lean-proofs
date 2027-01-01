module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Lie.Hom

/-!
# Eigenspaces of a split element of a Lie algebra

Let `𝔰` be a finite-dimensional Lie algebra over a field `F` of characteristic zero. An element `h`
is *split* if `ad h` is diagonalizable over `F`.

* `eig h I`: the sum of the eigenspaces of `ad h` with eigenvalues in the set `I`.
* `IsSplit F h`: the element `h` is split.
-/

@[expose] public section

open Set Module

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [LieRing 𝔰] [LieAlgebra F 𝔰]

/-! ### Sums of eigenspaces -/

/-- The sum of the eigenspaces of `ad h` for the eigenvalues in `I`. -/
def eig (h : 𝔰) (I : Set F) : Submodule F 𝔰 := ⨆ c ∈ I, (LieAlgebra.ad F 𝔰 h).eigenspace c

variable {h : 𝔰} {I J K : Set F}

/-- An eigenvector of `ad h` for an eigenvalue in `I` lies in `eig h I`. -/
theorem mem_eig_of_lie {c : F} (hc : c ∈ I) {x : 𝔰} (hx : ⁅h, x⁆ = c • x) : x ∈ eig h I :=
  Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc (Module.End.mem_eigenspace_iff.2 hx))

@[elab_as_elim]
theorem eig_induction {P : (x : 𝔰) → x ∈ eig h I → Prop}
    (hom : ∀ (c : F) (hc : c ∈ I) (x : 𝔰) (hx : ⁅h, x⁆ = c • x), P x (mem_eig_of_lie hc hx))
    (zero : P 0 (zero_mem _))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy)) {x : 𝔰} (hx : x ∈ eig h I) :
    P x hx := by
  suffices ∃ hx, P x hx from this.2
  refine Submodule.iSup_induction (motive := fun x => ∃ hx, P x hx) _ hx (fun c y hy => ?_)
    ⟨_, zero⟩ fun x y ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, add x y _ _ hx hy⟩
  refine Submodule.iSup_induction (motive := fun x => ∃ hx, P x hx) _ hy (fun hc z hz => ?_)
    ⟨_, zero⟩ fun x y ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, add x y _ _ hx hy⟩
  exact ⟨_, hom c hc z (Module.End.mem_eigenspace_iff.1 hz)⟩

theorem mem_eig_singleton {c : F} {x : 𝔰} : x ∈ eig h {c} ↔ ⁅h, x⁆ = c • x := by
  rw [eig, iSup_singleton]
  exact Module.End.mem_eigenspace_iff

theorem eig_mono (hIJ : I ⊆ J) : eig h I ≤ eig h J := biSup_mono fun _ hc => hIJ hc

theorem eig_empty : eig h (∅ : Set F) = ⊥ := by simp [eig]

theorem eig_union : eig h (I ∪ J) = eig h I ⊔ eig h J := iSup_union

theorem self_mem_eig (h0 : (0 : F) ∈ I) : h ∈ eig h I := mem_eig_of_lie h0 (by simp)

/-- The bracket adds the eigenvalues. -/
theorem lie_mem_eig {x y : 𝔰} (hx : x ∈ eig h I) (hy : y ∈ eig h J)
    (hIJ : ∀ a ∈ I, ∀ b ∈ J, a + b ∈ K) : ⁅x, y⁆ ∈ eig h K := by
  induction hx using eig_induction with
  | zero => simp
  | add x x' _ _ hx hx' => rw [add_lie]; exact add_mem hx hx'
  | hom a ha x hx =>
    induction hy using eig_induction with
    | zero => simp
    | add y y' _ _ hy hy' => rw [lie_add]; exact add_mem hy hy'
    | hom b hb y hy =>
      refine mem_eig_of_lie (hIJ a ha b hb) ?_
      rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]

/-- The sums of the eigenspaces for two disjoint sets of eigenvalues are disjoint. -/
theorem disjoint_eig (hIJ : Disjoint I J) : Disjoint (eig h I) (eig h J) :=
  (LieAlgebra.ad F 𝔰 h).eigenspaces_iSupIndep.disjoint_biSup_biSup hIJ

theorem eig_zero (h0 : (0 : F) ∈ I) : eig (0 : 𝔰) I = ⊤ :=
  eq_top_iff.2 fun x _ => mem_eig_of_lie h0 (by simp)

theorem eig_smul {t : F} (ht : t ≠ 0) : eig (t • h) I = eig h {c | t * c ∈ I} := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · induction hx using eig_induction with
    | zero => simp
    | add x x' _ _ hx hx' => exact add_mem hx hx'
    | hom a ha x hx =>
      refine mem_eig_of_lie (c := t⁻¹ * a) (by simpa [mul_inv_cancel_left₀ ht] using ha) ?_
      rw [mul_smul, ← hx, smul_lie, inv_smul_smul₀ ht]
  · induction hx using eig_induction with
    | zero => simp
    | add x x' _ _ hx hx' => exact add_mem hx hx'
    | hom a ha x hx =>
      exact mem_eig_of_lie (c := t * a) ha (by rw [smul_lie, hx, mul_smul])

theorem eig_neg : eig (-h) I = eig h {c | -c ∈ I} := by
  have := eig_smul (h := h) (I := I) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simpa using this

/-- Automorphisms map the eigenspaces of `ad h` to those of `ad (g h)`. -/
theorem map_eig (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) {x : 𝔰} (hx : x ∈ eig h I) : g x ∈ eig (g h) I := by
  induction hx using eig_induction with
  | zero => simp
  | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
  | hom a ha x hx => exact mem_eig_of_lie ha (by rw [← LieEquiv.map_lie, hx, map_smul])

/-! ### Split elements -/

variable (F) in
/-- The element `h` is *split*: `ad h` is diagonalizable over `F`. -/
def IsSplit (h : 𝔰) : Prop := eig h (univ : Set F) = ⊤

/-- The element `0` is split. -/
theorem isSplit_zero : IsSplit F (0 : 𝔰) := eig_zero (mem_univ 0)

/-- The image of a split element under an automorphism is split. -/
theorem IsSplit.map (hh : IsSplit F h) (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) : IsSplit F (g h) := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← g.apply_symm_apply x]
  exact map_eig g (hh ▸ Submodule.mem_top)

/-- Multiples of split elements are split. -/
theorem IsSplit.smul (hh : IsSplit F h) (t : F) : IsSplit F (t • h) := by
  by_cases ht : t = 0
  · rw [ht, zero_smul]
    exact isSplit_zero
  · rw [IsSplit, eig_smul ht]
    simp only [mem_univ, ofPred_true]
    exact hh

theorem IsSplit.neg (hh : IsSplit F h) : IsSplit F (-h) := by simpa using hh.smul (-1)

/-- For a split element, complementary sets of eigenvalues give complementary subspaces. -/
theorem IsSplit.isCompl (hh : IsSplit F h) (hIJ : IsCompl I J) : IsCompl (eig h I) (eig h J) := by
  refine ⟨disjoint_eig hIJ.disjoint, codisjoint_iff.2 ?_⟩
  rw [← eig_union, show I ∪ J = univ from hIJ.sup_eq_top]
  exact hh

/-- A vector in `eig h I` has a component for every part of `I`. -/
theorem exists_add_of_mem_eig (hIJ : I ⊆ J ∪ K) {x : 𝔰} (hx : x ∈ eig h I) :
    ∃ y ∈ eig h J, ∃ z ∈ eig h K, y + z = x := by
  have h₁ := eig_mono hIJ hx
  rw [eig_union] at h₁
  exact Submodule.mem_sup.1 h₁

/-- A subspace that is invariant under `ad h` and does not contain eigenvectors with eigenvalues
outside of `I` lies in `eig h I`. -/
theorem IsSplit.le_eig [Module.Finite F 𝔰] (hh : IsSplit F h) {p : Submodule F 𝔰}
    (hp : ∀ x ∈ p, ⁅h, x⁆ ∈ p) (h' : ∀ c ∉ I, ∀ x ∈ p, ⁅h, x⁆ = c • x → x = 0) : p ≤ eig h I := by
  have h₁ : p = ⨆ c, p ⊓ (LieAlgebra.ad F 𝔰 h).eigenspace c := by
    refine Submodule.eq_iSup_inf_genEigenspace 1 hp ?_
    rw [← hh, eig]
    simp [Module.End.eigenspace]
  rw [h₁]
  refine iSup_le fun c x hx => ?_
  have hx' := Module.End.mem_eigenspace_iff.1 hx.2
  by_cases hc : c ∈ I
  · exact mem_eig_of_lie hc hx'
  · rw [h' c hc x hx.1 hx']
    exact zero_mem _

end P0109.Noncompact
