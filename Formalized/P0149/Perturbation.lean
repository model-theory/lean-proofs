module

public import Formalized.P0149.Expansion
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Perturbations through a plane

Let T assign a linear map E → Y to each point x of the ambient space X. For a linear
map u from a plane to Y we may perturb T(x) by any u ∘ P in the range of T. The
codimension bound on the range of T gives a coordinate of the plane on which these
perturbations produce a space of linear forms of dimension at least dim(E)/2.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

abbrev Plane (p : ℕ) := ZMod p × ZMod p

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]

theorem dim_plane (p : ℕ) [Fact p.Prime] : finrank (ZMod p) (Plane p) = 2 := by
  rw [finrank_prod, finrank_self]

/-- Having sufficiently many possible restrictions on all independent tuples. -/
def Rich (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) : Prop :=
  ∀ s (v : Fin s → E), LinearIndependent (ZMod p) v →
    (finrank (ZMod p) Y - 1) * s ≤ finrank (ZMod p) ((observe v).comp T).range

/-- The vector space of permitted perturbations. -/
def steps (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) (u : Plane p →ₗ[ZMod p] Y) :
    Submodule (ZMod p) (E →ₗ[ZMod p] Plane p) :=
  T.range.comap (LinearMap.compRight (ZMod p) u)

theorem lift_step (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) (u : Plane p →ₗ[ZMod p] Y)
    (P : steps T u) : ∃ x, T x = u.comp P.val :=
  P.property

/-- Values of one coordinate of a perturbation. -/
def coord (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) (u : Plane p →ₗ[ZMod p] Y)
    (π : Plane p →ₗ[ZMod p] ZMod p) : steps T u →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p :=
  (LinearMap.compRight (ZMod p) π).comp (steps T u).subtype

theorem coord_apply (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) (u : Plane p →ₗ[ZMod p] Y)
    (π : Plane p →ₗ[ZMod p] ZMod p) (P : steps T u) (y : E) :
    coord T u π P y = π (P.val y) := rfl

variable [Finite E] [Finite Y] {T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y}

theorem Rich.rank (h : Rich T) :
    (finrank (ZMod p) Y - 1) * finrank (ZMod p) E ≤ finrank (ZMod p) T.range := by
  let b := finBasis (ZMod p) E
  have hle := h _ b b.linearIndependent
  rw [range_comp, ← Submodule.range_subtype T.range, ← range_comp] at hle
  exact hle.trans (finrank_range_le _)

theorem Rich.codim (h : Rich T) :
    finrank (ZMod p) ((E →ₗ[ZMod p] Y) ⧸ T.range) ≤ finrank (ZMod p) E := by
  have hr := h.rank
  have hn := T.range.finrank_quotient_add_finrank
  rw [finrank_linearMap, Nat.mul_comm] at hn
  rw [Nat.sub_mul, one_mul] at hr
  omega

theorem Rich.dim_steps (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) :
    finrank (ZMod p) E ≤ finrank (ZMod p) (steps T u) := by
  let G : (E →ₗ[ZMod p] Plane p) →ₗ[ZMod p] ((E →ₗ[ZMod p] Y) ⧸ T.range) :=
    T.range.mkQ.comp (LinearMap.compRight (ZMod p) u)
  have he : G.ker = steps T u := by
    unfold G steps
    rw [ker_comp, Submodule.ker_mkQ]
  have hn := G.finrank_range_add_finrank_ker
  rw [he, finrank_linearMap, dim_plane] at hn
  have hr := G.range.finrank_le.trans h.codim
  omega

theorem rank_flip {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    (f : U →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p) :
    finrank (ZMod p) f.flip.range = finrank (ZMod p) f.range := by
  let e := Module.evalEquiv (ZMod p) E
  have he : f.flip = f.dualMap.comp e.toLinearMap := rfl
  rw [he, range_comp_of_range_eq_top _ (range_eq_top.mpr e.surjective),
    finrank_range_dualMap_eq_finrank_range]

omit [Finite E] in
theorem two_ranks {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    (f g : U →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p) (hi : Injective (f.prod g)) :
    finrank (ZMod p) U ≤ finrank (ZMod p) f.range + finrank (ZMod p) g.range := by
  have hj : Injective (f.comp g.ker.subtype) := by
    intro x y h
    exact Subtype.ext (hi (Prod.ext h ((mem_ker.mp x.property).trans (mem_ker.mp y.property).symm)))
  have hl := Submodule.finrank_mono (range_comp_le_range g.ker.subtype f)
  rw [finrank_range_of_inj hj] at hl
  have hn := g.finrank_range_add_finrank_ker
  omega

theorem Rich.exists_coord (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) :
    ∃ π : Plane p →ₗ[ZMod p] ZMod p,
      2 * finrank (ZMod p) (coord T u π).flip.ker ≤ finrank (ZMod p) E := by
  let π₁ : Plane p →ₗ[ZMod p] ZMod p := LinearMap.fst _ _ _
  let π₂ : Plane p →ₗ[ZMod p] ZMod p := LinearMap.snd _ _ _
  let f := coord T u π₁
  let g := coord T u π₂
  have hi : Injective (f.prod g) := by
    intro P Q he
    have h₁ : f P = f Q := congrArg Prod.fst he
    have h₂ : g P = g Q := congrArg Prod.snd he
    apply Subtype.ext
    refine LinearMap.ext fun y => Prod.ext ?_ ?_
    · exact DFunLike.congr_fun h₁ y
    · exact DFunLike.congr_fun h₂ y
  have hl := two_ranks (U := ↥(steps T u)) (E := E) (p := p) f g hi
  have hd := h.dim_steps u
  have hf := f.flip.finrank_range_add_finrank_ker
  have hg := g.flip.finrank_range_add_finrank_ker
  have hrf := rank_flip (p := p) (E := E) (U := ↥(steps T u)) f
  have hrg := rank_flip (p := p) (E := E) (U := ↥(steps T u)) g
  by_cases hc : 2 * finrank (ZMod p) f.flip.ker ≤ finrank (ZMod p) E
  · exact ⟨π₁, hc⟩
  exact ⟨π₂, show 2 * finrank (ZMod p) g.flip.ker ≤ finrank (ZMod p) E by omega⟩

/-- Fix the coordinate before choosing the point of X. -/
def Rich.pick (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) : Plane p →ₗ[ZMod p] ZMod p :=
  (h.exists_coord u).choose

def Rich.readout (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) :
    E →ₗ[ZMod p] steps T u →ₗ[ZMod p] ZMod p :=
  (coord T u (h.pick u)).flip

theorem Rich.readout_bound (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) :
    2 * finrank (ZMod p) (h.readout u).ker ≤ finrank (ZMod p) E :=
  (h.exists_coord u).choose_spec

omit [Finite E] in
theorem surj_coord_aux {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    (f : U →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p) {s : ℕ} {v : Fin s → E}
    (hv : LinearIndependent (ZMod p) (f.flip ∘ v)) :
    Surjective ((observe v).comp f) := by
  intro b
  obtain ⟨g, hg⟩ := observe_surj (Y := ZMod p) hv b
  obtain ⟨P, hP⟩ := (Module.evalEquiv (ZMod p) U).surjective g
  subst g
  exact ⟨P, hg⟩

/-- Independent readouts allow arbitrary changes on the given tuple. -/
theorem Rich.surj_coord (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) {s : ℕ} {v : Fin s → E}
    (hv : LinearIndependent (ZMod p) (h.readout u ∘ v)) :
    Surjective ((observe v).comp (coord T u (h.pick u))) := by
  unfold readout at hv
  refine surj_coord_aux (U := ↥(steps T u)) (E := E) (p := p) (v := v) (coord T u (h.pick u)) ?_
  exact hv

end

end P0149
