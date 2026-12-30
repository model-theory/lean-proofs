module

public import Formalized.P0102.Extensions.Chain
public import Formalized.P0102.Places.Main
public import Formalized.P0102.PlaneLift.Main

/-!
# Every globally valued field has an extension with small defects

The main results have no hypothesis.

* `P0102.GVFHeight.exists_extension_smallDefects`: every globally valued field has an algebraically
  closed extension whose defect in rank `r` is at most `c_r ρ`. Here `ρ = ht 2 / log 2`, and the
  number `c_r = P0102.siegelConst r` depends only on `r`.
* `P0102.GVFHeight.exists_extension_finiteDefects`: so all defects of this extension are finite. If
  `ht 2 = 0`, then they are `0`.

The proof has three steps. Each of them is a theorem of another file.

1. A global height on a countable field is an integral over absolute values (`P0102.hasRepr` in
   `Formalized.P0102.Places.Main`).
2. Let `P` be a plane over a countable algebraically closed globally valued field `K`, let `h(P)` be
   its Plücker height, and let `λ` be a lower bound for the heights of its nonzero vectors. Then
   the height of `K` extends to the field of rational functions `K(X)` in such a way that `P`
   contains a vector over `K(X)` whose height is at most `h(P) - λ`, up to a multiple of `ρ`
   (`P0102.hasPlaneLift` in `Formalized.P0102.PlaneLift.Main`).
3. By induction on the rank, finitely many subspaces over `K` get bases of small height in one
   extension. An ultraproduct treats all subspaces over `K` at once, and the union of a chain of
   extensions has small defects for its own subspaces (`P0102.GVFHeight.exists_extension_defectLE`
   in `Formalized.P0102.Extensions.Chain`).

The paper on P0102 has a stronger statement, with the bound `ρ r log r` in the place of `c_r ρ`
(Proposition 2.10). There it follows from the existential closedness of the standard fields, which
the paper takes from the literature (Fact 2.7). The number `c_r` is of the order `r ^ 2`, so the
extension here need not satisfy condition (S). But finite defects are all that the proof of
existential closedness needs (Proposition 3.7 of the paper), and so the existential closedness of
the standard fields becomes a consequence.
-/

@[expose] public section

universe w

namespace P0102.GVFHeight

variable {e : ℝ} {L : Type w} [Field L]

/-- Every globally valued field has an algebraically closed extension whose defect in every rank
`r` is at most `c_r ρ`, where `c_r = siegelConst r` depends only on `r`, and `ρ = ht 2 / log 2`. -/
theorem exists_extension_smallDefects (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
        ∀ r : ℕ, H'.DefectLE r (siegelConst r * H'.rho) :=
  exists_extension_defectLE (hasPlaneLift hasRepr) H

/-- Every globally valued field has an algebraically closed extension all of whose defects are
finite. This is a weak form of Proposition 2.10 of the paper on P0102. -/
theorem exists_extension_finiteDefects (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
        ∀ r : ℕ, 1 ≤ r → ∃ c, H'.DefectLE r c := by
  obtain ⟨U, _, hU, H', g, hg, h⟩ := H.exists_extension_smallDefects
  exact ⟨U, _, hU, H', g, hg, fun r _ => ⟨_, h r⟩⟩

end P0102.GVFHeight
