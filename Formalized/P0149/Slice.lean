module

public import Formalized.P0149.Perturbation

/-!
# Directions orthogonal to a subspace

For a symmetric bilinear map, the rows indexed by directions orthogonal to H
vanish on H. Expansion thus bounds the number of independent such directions
in terms of the codimension of H.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Type*}
  [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

/-- Directions on which the bilinear map vanishes against all of H. -/
def slice (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X) :
    Submodule (ZMod p) X :=
  (M.compl₂ H.subtype).ker

theorem mem_slice {M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y} {H : Submodule (ZMod p) X} {y : X} :
    y ∈ slice M H ↔ (M y).comp H.subtype = 0 := Iff.rfl

/-- Restrict the second argument to the directions orthogonal to H. -/
def along (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X) :
    X →ₗ[ZMod p] slice M H →ₗ[ZMod p] Y :=
  M.compl₂ (slice M H).subtype

theorem along_apply (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X)
    (z : X) (y : slice M H) : along M H z y = M z y.val := rfl

/-- Separate a point from all representatives by a single linear functional. -/
theorem exists_separator {r : ℕ} (g : Fin r → X) (hr : r < finrank (ZMod p) X) :
    ∃ (x : X) (ℓ : X →ₗ[ZMod p] ZMod p), ℓ x = 1 ∧ ∀ i, ℓ (g i) = 0 := by
  have hlt : Submodule.span (ZMod p) (Set.range g) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    exact hr.not_ge (by simpa using finrank_le_of_span_eq_top h)
  obtain ⟨ℓ, hℓ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨x, hx⟩ := LinearMap.surjective_iff_ne_zero.mpr hℓ 1
  exact ⟨x, ℓ, hx, fun i => hk (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- The slice has bounded dimension and expansion holds on every independent tuple in it. -/
theorem Expands.slice_bound [Finite X] [Finite Y] {M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y} {b : ℕ}
    (h : Expands M (b + 1)) (hsymm : ∀ x y, M x y = M y x)
    (H : Submodule (ZMod p) X)
    (hd : finrank (ZMod p) (X ⧸ H) < (finrank (ZMod p) Y - 1) * (b + 1)) :
    finrank (ZMod p) (slice M H) ≤ b ∧ Rich (along M H) := by
  let E := slice M H
  have hr (s : ℕ) (hs : s ≤ b + 1) (v : Fin s → E) (hv : LinearIndependent (ZMod p) v) :
      (finrank (ZMod p) Y - 1) * s ≤ finrank (ZMod p) (row M (E.subtype ∘ v)).range :=
    h s hs _ (hv.map' E.subtype (ker_eq_bot.mpr E.subtype_injective))
  have he : finrank (ZMod p) E ≤ b := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt hlt)
    let L := row M (E.subtype ∘ v)
    have hk : H ≤ L.ker := by
      intro x hx
      apply mem_ker.mpr
      funext i
      change M x (v i).val = 0
      rw [hsymm]
      exact DFunLike.congr_fun (mem_slice.mp (v i).property) (⟨x, hx⟩ : H)
    have hdim := Submodule.finrank_mono hk
    have hn := L.finrank_range_add_finrank_ker
    have hq := H.finrank_quotient_add_finrank
    have hbound : finrank (ZMod p) L.range ≤ finrank (ZMod p) (X ⧸ H) := by omega
    exact hd.not_ge ((hr _ le_rfl v hv).trans hbound)
  refine ⟨he, fun s v hv => hr s ?_ v hv⟩
  have hs : s ≤ finrank (ZMod p) E := by simpa using hv.fintype_card_le_finrank
  exact hs.trans (he.trans (Nat.le_succ b))

end

end P0149
